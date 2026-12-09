import os
import sys
from heapq import heappush, heappop


def find_input():
    env_in = os.environ.get("SPB_INPUT")
    env_out = os.environ.get("SPB_OUTPUT")
    if env_in and env_out:
        return env_in, env_out
    if len(sys.argv) >= 3:
        return sys.argv[1], sys.argv[2]
    in_dir = "/input"
    if os.path.isdir(in_dir):
        names = [n for n in os.listdir(in_dir) if n.endswith(".in")]
        if names:
            names.sort()
            stem = names[0][:-3]
            return os.path.join(in_dir, names[0]), "/output/" + stem + ".out"
    return None, None


def solve(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    n, m, q = nums[0], nums[1], nums[2]
    adj = [[] for _ in range(n)]
    i = 3
    for _ in range(m):
        u = nums[i]
        v = nums[i + 1]
        w = nums[i + 2]
        i += 3
        if u != v:
            adj[u].append((v, w))
    answers = [-1] * q
    by_source = {}
    for qi in range(q):
        s = nums[i]
        t = nums[i + 1]
        i += 2
        if s == t:
            answers[qi] = 0
        else:
            by_source.setdefault(s, []).append((t, qi))
    if m == 0:
        return ("\n".join(map(str, answers)) + "\n").encode()
    INF = 1 << 62
    dist = [INF] * n
    for s, items in by_source.items():
        targets = set()
        for t, _qi in items:
            targets.add(t)
        remaining = len(targets)
        touched = [s]
        dist[s] = 0
        heap = [(0, s)]
        while heap and remaining:
            d, u = heappop(heap)
            if d != dist[u]:
                continue
            if u in targets:
                targets.discard(u)
                remaining -= 1
                if not remaining:
                    break
            for v, w in adj[u]:
                nd = d + w
                if nd < dist[v]:
                    if dist[v] == INF:
                        touched.append(v)
                    dist[v] = nd
                    heappush(heap, (nd, v))
        for t, qi in items:
            dv = dist[t]
            answers[qi] = dv if dv != INF else -1
        for v in touched:
            dist[v] = INF
    return ("\n".join(map(str, answers)) + "\n").encode()


def main():
    in_path, out_path = find_input()
    if in_path is None:
        return
    with open(in_path, "rb") as f:
        data = f.read()
    out = solve(data)
    out_dir = os.path.dirname(out_path)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(out_path, "wb") as f:
        f.write(out)


if __name__ == "__main__":
    main()
