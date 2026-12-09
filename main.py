import os
import sys
from heapq import heappush, heappop


def solve_ints(a):
    n = a[0]
    m = a[1]
    q = a[2]
    ans = [0] * q
    p = 3 + 3 * m
    if m == 0:
        qs = a[p::2]
        qt = a[p + 1::2]
        for i in range(q):
            ans[i] = 0 if qs[i] == qt[i] else -1
        return ans

    adj = [[] for _ in range(n)]
    us = a[3:3 + 3 * m:3]
    vs = a[4:3 + 3 * m:3]
    ws = a[5:3 + 3 * m:3]
    maxw = max(ws)
    for u, v, w in zip(us, vs, ws):
        if u != v:
            adj[u].append((w << 15) | v)

    groups = {}
    get = groups.get
    qs = a[p::2]
    qt = a[p + 1::2]
    for i in range(q):
        s = qs[i]
        t = qt[i]
        if s == t:
            ans[i] = 0
        else:
            g = get(s)
            if g is None:
                groups[s] = [(t, i)]
            else:
                g.append((t, i))

    dist = [0] * n
    stamp = [0] * n
    tflag = bytearray(n)
    cur = 0
    push = heappush
    pop = heappop
    MASK = 32767

    if maxw <= 64:
        size = maxw + 1
        for s, lst in groups.items():
            cur += 1
            dts = []
            for t, _i in lst:
                if not tflag[t]:
                    tflag[t] = 1
                    dts.append(t)
            remaining = len(dts)
            buckets = [[] for _ in range(size)]
            stamp[s] = cur
            dist[s] = 0
            buckets[0].append(s)
            nonempty = 1
            d = 0
            bi = 0
            while nonempty:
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
            for t in dts:
                tflag[t] = 0
            for t, i in lst:
                ans[i] = dist[t] if stamp[t] == cur else -1
        return ans

    INF = 1 << 62
    radj = None
    df = [INF] * n
    db = [INF] * n
    few_sources = len(groups) <= 8
    for s, lst in groups.items():
        cur += 1
        dts = []
        for t, _i in lst:
            if not tflag[t]:
                tflag[t] = 1
                dts.append(t)
        if few_sources and n >= 2000 and len(dts) <= 6:
            if radj is None:
                radj = [[] for _ in range(n)]
                for u, v, w in zip(us, vs, ws):
                    if u != v:
                        radj[v].append((w << 15) | u)
            pair_ans = {}
            for t in dts:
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
                pair_ans[t] = mu if mu != INF else -1
                for v in tf:
                    df[v] = INF
                for v in tb:
                    db[v] = INF
            for t, i in lst:
                ans[i] = pair_ans[t]
            for t in dts:
                tflag[t] = 0
            continue
        remaining = len(dts)
        stamp[s] = cur
        dist[s] = 0
        heap = [s]
        while heap:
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
        for t in dts:
            tflag[t] = 0
        for t, i in lst:
            ans[i] = dist[t] if stamp[t] == cur else -1
    return ans


def run_file(in_path, out_path):
    with open(in_path, "rb") as f:
        data = f.read()
    a = list(map(int, data.split()))
    ans = solve_ints(a)
    out_dir = os.path.dirname(out_path)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(out_path, "w") as f:
        f.write("\n".join(map(str, ans)))
        f.write("\n")


def main():
    env_in = os.environ.get("SPB_INPUT")
    env_out = os.environ.get("SPB_OUTPUT")
    if env_in and env_out:
        run_file(env_in, env_out)
        return
    argv = sys.argv
    if len(argv) >= 3:
        in_dir = argv[1]
        out_dir = argv[2]
    else:
        in_dir = os.environ.get("SPB_INPUT_DIR", "/input")
        out_dir = os.environ.get("SPB_OUTPUT_DIR", "/output")
    if not os.path.isdir(in_dir):
        return
    for name in sorted(os.listdir(in_dir)):
        if name.endswith(".in"):
            run_file(os.path.join(in_dir, name),
                     os.path.join(out_dir, name[:-3] + ".out"))


if __name__ == "__main__":
    main()
