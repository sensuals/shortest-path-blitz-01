import os

_TRANS = bytes.maketrans(b" \n", b",,")
INF = 1 << 62


def solve(a):
    n = a[0]
    m = a[1]
    q = a[2]
    p = 3 + 3 * m
    qs = a[p::2]
    qt = a[p + 1::2]
    if m == 0:
        return [0 if s == t else -1 for s, t in zip(qs, qt)]
    ans = [0] * q
    SH = n.bit_length()
    MASK = (1 << SH) - 1
    us = a[3:3 + 3 * m:3]
    vs = a[4:3 + 3 * m:3]
    ws = a[5:3 + 3 * m:3]
    maxw = max(ws)

    groups = {}
    get = groups.get
    for i, (s, t) in enumerate(zip(qs, qt)):
        if s != t:
            g = get(s)
            if g is None:
                groups[s] = [(t, i)]
            else:
                g.append((t, i))
    if not groups:
        return ans
    reps_by = {}
    maxtg = 0
    for s, lst in groups.items():
        r = list({t for t, _ in lst})
        reps_by[s] = r
        if len(r) > maxtg:
            maxtg = len(r)
    bidir_gate = len(groups) <= 8 and n >= 2000 and maxtg <= 6

    adj = [[] for _ in range(n)]
    rep = None
    off = None
    if not bidir_gate and maxw > 512 and len(groups) <= 32 and m <= 3 * n:
        indeg = [0] * n
        outdeg = [0] * n
        pred = [-1] * n
        pw = [0] * n
        for u, v, w in zip(us, vs, ws):
            if u != v:
                indeg[v] += 1
                outdeg[u] += 1
                pred[v] = u
                pw[v] = w
        absorb = bytearray(n)
        alist = []
        state = bytearray(n)
        for s in groups:
            state[s] = 2
        chain = 0
        for i in range(n):
            if indeg[i] == 1 and state[i] != 2:
                absorb[i] = 1
                alist.append(i)
                if outdeg[i] == 1:
                    chain += 1
            else:
                state[i] = 2
        if chain * 4 >= n:
            rep = list(range(n))
            off = [0] * n
            for i in alist:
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
                    adj[rep[u]].append(((w + off[u]) << SH) | v)
        else:
            rep = None
    if rep is None:
        for u, v, w in zip(us, vs, ws):
            if u != v:
                adj[u].append((w << SH) | v)

    tflag = bytearray(n)

    if maxw <= 128 and not bidir_gate:
        size = maxw + 1
        dist = [0] * n
        stamp = [0] * n
        cur = 0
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
                        w = e >> SH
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

    from _heapq import heappush as push, heappop as pop

    fresh = len(groups) * n <= 400000
    has_out = bytearray(map(bool, adj)) if fresh else None
    dist = [0] * n
    stamp = [0] * n
    cur = 0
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
                        radj[v].append((w << SH) | u)
            pair_ans = {}
            for t in reps:
                tf = [s]
                tb = [t]
                df[s] = 0
                db[t] = 0
                hf = [s]
                hb = [t]
                mu = INF
                while hf and hb:
                    topf = hf[0] >> SH
                    topb = hb[0] >> SH
                    if topf + topb >= mu:
                        break
                    if topf <= topb:
                        key = pop(hf)
                        d = key >> SH
                        v = key & MASK
                        if d != df[v]:
                            continue
                        dvb = db[v]
                        if dvb != INF and d + dvb < mu:
                            mu = d + dvb
                        for e in adj[v]:
                            nd = d + (e >> SH)
                            to = e & MASK
                            dto = df[to]
                            if nd < dto:
                                if dto == INF:
                                    tf.append(to)
                                df[to] = nd
                                push(hf, (nd << SH) | to)
                            dtb = db[to]
                            if dtb != INF and nd + dtb < mu:
                                mu = nd + dtb
                    else:
                        key = pop(hb)
                        d = key >> SH
                        v = key & MASK
                        if d != db[v]:
                            continue
                        dvf = df[v]
                        if dvf != INF and d + dvf < mu:
                            mu = d + dvf
                        for e in radj[v]:
                            nd = d + (e >> SH)
                            to = e & MASK
                            dto = db[to]
                            if nd < dto:
                                if dto == INF:
                                    tb.append(to)
                                db[to] = nd
                                push(hb, (nd << SH) | to)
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

        if rep is not None:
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
            D = [None] * n
            D[s] = 0
            if tflag[s]:
                tflag[s] = 0
                remaining -= 1
            heap = [s]
            while heap and remaining:
                key = pop(heap)
                d = key >> SH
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
                    nd = d + (e >> SH)
                    dto = D[to]
                    if dto is None or nd < dto:
                        D[to] = nd
                        if pf[to]:
                            push(heap, (nd << SH) | to)
            if tinfo is not None:
                for r, o, i in tinfo:
                    dt = D[r]
                    ans[i] = dt + o if dt is not None else -1
            else:
                for t, i in lst:
                    dt = D[t]
                    ans[i] = dt if dt is not None else -1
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
                d = key >> SH
                v = key & MASK
                if d != dist[v]:
                    continue
                if tflag[v]:
                    tflag[v] = 0
                    remaining -= 1
                    if remaining == 0:
                        break
                for e in adj[v]:
                    nd = d + (e >> SH)
                    to = e & MASK
                    if stamp[to] != cur:
                        stamp[to] = cur
                        dist[to] = nd
                        push(heap, (nd << SH) | to)
                    elif nd < dist[to]:
                        dist[to] = nd
                        push(heap, (nd << SH) | to)
            if tinfo is not None:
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
        from _json import make_scanner

        class Ctx:
            object_hook = None
            parse_int = int
            parse_float = float
            object_pairs_hook = None
            strict = True

            def parse_constant(self, x):
                return float(x)

        ctx = Ctx()
        ctx.memo = {}
        scan = make_scanner(ctx)
        a = scan("[" + data.translate(_TRANS).decode()[:-1] + "]", 0)[0]
    ans = solve(a)
    fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(fd, ("\n".join(map(str, ans)) + "\n").encode())
    os.close(fd)


def main():
    import gc
    gc.disable()
    env_in = os.environ.get("SPB_INPUT")
    env_out = os.environ.get("SPB_OUTPUT")
    if env_in and env_out:
        run_file(env_in, env_out)
        os._exit(0)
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
