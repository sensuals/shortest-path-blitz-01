import os
import sys
import gc

_TRANS = bytes.maketrans(b" \n", b",,")
MASK = 32767
INF = 1 << 62


def solve_ints(a):
    n = a[0]
    m = a[1]
    q = a[2]
    ans = [0] * q
    p = 3 + 3 * m
    qs = a[p::2]
    qt = a[p + 1::2]
    if m == 0:
        for i in range(q):
            ans[i] = 0 if qs[i] == qt[i] else -1
        return ans

    from _heapq import heappush as push, heappop as pop

    us = a[3:3 + 3 * m:3]
    vs = a[4:3 + 3 * m:3]
    ws = a[5:3 + 3 * m:3]
    maxw0 = max(ws)

    groups = {}
    get = groups.get
    for i, (s, t) in enumerate(zip(qs, qt)):
        if s == t:
            ans[i] = 0
        else:
            g = get(s)
            if g is None:
                groups[s] = [(t, i)]
            else:
                g.append((t, i))
    if not groups:
        return ans

    tflag = bytearray(n)
    reps_by = {}
    maxtg = 0
    for s, lst in groups.items():
        reps = []
        for t, _i in lst:
            if not tflag[t]:
                tflag[t] = 1
                reps.append(t)
        for t in reps:
            tflag[t] = 0
        reps_by[s] = reps
        if len(reps) > maxtg:
            maxtg = len(reps)
    bidir_gate = len(groups) <= 8 and n >= 2000 and maxtg <= 6

    do_absorb = False
    rep = None
    off = None
    adj = [[] for _ in range(n)]
    if not bidir_gate and len(groups) <= 32 and maxw0 > 512:
        indeg = [0] * n
        pred = [-1] * n
        pw = [0] * n
        for u, v, w in zip(us, vs, ws):
            if u != v:
                indeg[v] += 1
                pred[v] = u
                pw[v] = w
        srcflag = bytearray(n)
        for s in groups:
            srcflag[s] = 1
        absorb = bytearray(n)
        absorb_list = []
        state = bytearray(n)
        for i in range(n):
            if indeg[i] == 1 and not srcflag[i]:
                absorb[i] = 1
                absorb_list.append(i)
            else:
                state[i] = 2
        if len(absorb_list) * 4 >= n:
            do_absorb = True
            rep = list(range(n))
            off = [0] * n
            for i in absorb_list:
                if state[i] == 2:
                    continue
                x = pred[i]
                if state[x] == 2:
                    rep[i] = rep[x]
                    off[i] = off[x] + pw[i]
                    state[i] = 2
                    continue
                path = [i]
                state[i] = 1
                while state[x] == 0:
                    state[x] = 1
                    path.append(x)
                    x = pred[x]
                if state[x] == 1:
                    idx = path.index(x)
                    for c in path[idx:]:
                        absorb[c] = 0
                        state[c] = 2
                    path = path[:idx]
                    if path:
                        acc = 0
                        for c in reversed(path):
                            acc += pw[c]
                            rep[c] = x
                            off[c] = acc
                            state[c] = 2
                    continue
                r = rep[x]
                acc = off[x]
                for c in reversed(path):
                    acc += pw[c]
                    rep[c] = r
                    off[c] = acc
                    state[c] = 2
            for u, v, w in zip(us, vs, ws):
                if not absorb[v]:
                    adj[rep[u]].append(((w + off[u]) << 15) | v)
            for i in range(n):
                av = adj[i]
                if len(av) > 128:
                    d = {}
                    for e in av:
                        to = e & MASK
                        w = e >> 15
                        old = d.get(to)
                        if old is None or w < old:
                            d[to] = w
                    adj[i] = [(w << 15) | to for to, w in d.items()]
            maxw = maxw0
    if not do_absorb:
        for u, v, w in zip(us, vs, ws):
            if u != v:
                adj[u].append((w << 15) | v)
        maxw = maxw0

    fresh = len(groups) * n <= 300000
    dist = [0] * n
    stamp = [0] * n
    cur = 0

    if maxw <= 512:
        size = maxw + 1
        for s, lst in groups.items():
            reps = reps_by[s]
            for r in reps:
                tflag[r] = 1
            remaining = len(reps)
            cur += 1
            stamp[s] = cur
            dist[s] = 0
            if tflag[s]:
                tflag[s] = 0
                remaining -= 1
            buckets = [[] for _ in range(size)]
            buckets[0].append(s)
            nonempty = 1
            d = 0
            bi = 0
            while nonempty and remaining:
                b = buckets[bi]
                while b:
                    v = b.pop()
                    nonempty -= 1
                    if dist[v] != d:
                        continue
                    if tflag[v]:
                        tflag[v] = 0
                        remaining -= 1
                        if remaining == 0:
                            break
                    for e in adj[v]:
                        w = e >> 15
                        nd = d + w
                        to = e & MASK
                        if stamp[to] != cur:
                            stamp[to] = cur
                            dist[to] = nd
                            j = bi + w
                            if j >= size:
                                j -= size
                            buckets[j].append(to)
                            nonempty += 1
                        elif nd < dist[to]:
                            dist[to] = nd
                            j = bi + w
                            if j >= size:
                                j -= size
                            buckets[j].append(to)
                            nonempty += 1
                if remaining == 0:
                    break
                d += 1
                bi += 1
                if bi == size:
                    bi = 0
                if not buckets[bi] and nonempty:
                    steps = 1
                    j = bi + 1
                    if j == size:
                        j = 0
                    while not buckets[j]:
                        steps += 1
                        j += 1
                        if j == size:
                            j = 0
                    d += steps
                    bi = j
            for t, i in lst:
                ans[i] = dist[t] if stamp[t] == cur else -1
            for r in reps:
                tflag[r] = 0
        return ans

    has_out = None
    if fresh:
        has_out = bytearray(map(bool, adj))

    radj = None
    df = [INF] * n
    db = [INF] * n
    for s, lst in groups.items():
        reps = reps_by[s]
        if bidir_gate:
            if radj is None:
                radj = [[] for _ in range(n)]
                for u, v, w in zip(us, vs, ws):
                    if u != v:
                        radj[v].append((w << 15) | u)
            pair_ans = {}
            for t in reps:
                if t == s:
                    pair_ans[t] = 0
                    continue
                tf = [s]
                tb = [t]
                df[s] = 0
                db[t] = 0
                hf = [s]
                hb = [t]
                mu = INF
                while hf and hb:
                    topf = hf[0] >> 15
                    topb = hb[0] >> 15
                    if topf + topb >= mu:
                        break
                    if topf <= topb:
                        key = pop(hf)
                        d = key >> 15
                        v = key & MASK
                        if d != df[v]:
                            continue
                        dvb = db[v]
                        if dvb != INF and d + dvb < mu:
                            mu = d + dvb
                        for e in adj[v]:
                            nd = d + (e >> 15)
                            to = e & MASK
                            dto = df[to]
                            if nd < dto:
                                if dto == INF:
                                    tf.append(to)
                                df[to] = nd
                                push(hf, (nd << 15) | to)
                            dtb = db[to]
                            if dtb != INF and nd + dtb < mu:
                                mu = nd + dtb
                    else:
                        key = pop(hb)
                        d = key >> 15
                        v = key & MASK
                        if d != db[v]:
                            continue
                        dvf = df[v]
                        if dvf != INF and d + dvf < mu:
                            mu = d + dvf
                        for e in radj[v]:
                            nd = d + (e >> 15)
                            to = e & MASK
                            dto = db[to]
                            if nd < dto:
                                if dto == INF:
                                    tb.append(to)
                                db[to] = nd
                                push(hb, (nd << 15) | to)
                            dtf = df[to]
                            if dtf != INF and nd + dtf < mu:
                                mu = nd + dtf
                pair_ans[t] = mu
                for v in tf:
                    df[v] = INF
                for v in tb:
                    db[v] = INF
            for t, i in lst:
                mu = pair_ans[t]
                ans[i] = mu if mu != INF else -1
            continue

        if do_absorb:
            areps = []
            tinfo = []
            for t, i in lst:
                r = rep[t]
                tinfo.append((r, off[t], i))
                if not tflag[r]:
                    tflag[r] = 1
                    areps.append(r)
        else:
            areps = reps
            tinfo = None
            for r in areps:
                tflag[r] = 1
        remaining = len(areps)

        if fresh:
            pf = bytearray(has_out)
            for r in areps:
                pf[r] = 1
            D = [INF] * n
            D[s] = 0
            if tflag[s]:
                tflag[s] = 0
                remaining -= 1
            heap = [s]
            while heap and remaining:
                key = pop(heap)
                d = key >> 15
                v = key & MASK
                if d != D[v]:
                    continue
                if tflag[v]:
                    tflag[v] = 0
                    remaining -= 1
                    if remaining == 0:
                        break
                for e in adj[v]:
                    to = e & MASK
                    nd = d + (e >> 15)
                    if nd < D[to]:
                        D[to] = nd
                        if pf[to]:
                            push(heap, (nd << 15) | to)
            if do_absorb:
                for r, o, i in tinfo:
                    dt = D[r]
                    ans[i] = dt + o if dt != INF else -1
            else:
                for t, i in lst:
                    dt = D[t]
                    ans[i] = dt if dt != INF else -1
        else:
            cur += 1
            stamp[s] = cur
            dist[s] = 0
            if tflag[s]:
                tflag[s] = 0
                remaining -= 1
            heap = [s]
            while heap and remaining:
                key = pop(heap)
                d = key >> 15
                v = key & MASK
                if d != dist[v]:
                    continue
                if tflag[v]:
                    tflag[v] = 0
                    remaining -= 1
                    if remaining == 0:
                        break
                for e in adj[v]:
                    nd = d + (e >> 15)
                    to = e & MASK
                    if stamp[to] != cur:
                        stamp[to] = cur
                        dist[to] = nd
                        push(heap, (nd << 15) | to)
                    elif nd < dist[to]:
                        dist[to] = nd
                        push(heap, (nd << 15) | to)
            if do_absorb:
                for r, o, i in tinfo:
                    ans[i] = dist[r] + o if stamp[r] == cur else -1
            else:
                for t, i in lst:
                    ans[i] = dist[t] if stamp[t] == cur else -1
        for r in areps:
            tflag[r] = 0
    return ans


def run_file(in_path, out_path):
    with open(in_path, "rb") as f:
        data = f.read()
    if len(data) < 8192:
        a = list(map(int, data.split()))
    else:
        from json import loads as _jloads
        a = _jloads(b"[" + data.translate(_TRANS)[:-1] + b"]")
    ans = solve_ints(a)
    out_dir = os.path.dirname(out_path)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(fd, ("\n".join(map(str, ans)) + "\n").encode())
    os.close(fd)


def main():
    gc.disable()
    env_in = os.environ.get("SPB_INPUT")
    env_out = os.environ.get("SPB_OUTPUT")
    if env_in and env_out:
        run_file(env_in, env_out)
        os._exit(0)
    argv = sys.argv
    if len(argv) >= 3:
        in_dir = argv[1]
        out_dir = argv[2]
    else:
        in_dir = os.environ.get("SPB_INPUT_DIR", "/input")
        out_dir = os.environ.get("SPB_OUTPUT_DIR", "/output")
    if not os.path.isdir(in_dir):
        os._exit(0)
    for name in sorted(os.listdir(in_dir)):
        if name.endswith(".in"):
            run_file(os.path.join(in_dir, name),
                     os.path.join(out_dir, name[:-3] + ".out"))
    os._exit(0)


if __name__ == "__main__":
    main()
