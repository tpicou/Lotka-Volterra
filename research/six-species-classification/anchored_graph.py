"""Finite path-sign exclusion of cycles with simultaneous feasible-support anchors."""
from functools import lru_cache
from itertools import permutations


def canonical_masks(rows):
    n = len(rows)
    arcs = [(j,i,rows[i][j] == "-") for i in range(n) for j in range(n)
            if i != j and rows[i][j] != "0"]
    degree = []
    for i in range(n):
        outgoing = {j for j in range(n) if j != i and rows[j][i] != "0"}
        incoming = {j for j in range(n) if j != i and rows[i][j] != "0"}
        degree.append(49*len(outgoing) + 7*len(incoming) + len(outgoing & incoming))
    sorted_degree = sorted(degree)
    return min((sum(1 << (6*p[j]+p[i]) for j,i,_ in arcs),
                sum(1 << (6*p[j]+p[i]) for j,i,negative in arcs if negative))
               for p in permutations(range(n)) if all(degree[i] == sorted_degree[p[i]] for i in range(n)))


@lru_cache(maxsize=1024)
def certifies_masks(n, graph, negative, limit=25000):
    full = (1 << n) - 1
    pos = [[0]*n for _ in range(full+1)]
    neg = [[0]*n for _ in range(full+1)]

    def trace(k, last, used, odd):
        for i in range(n):
            bit = 1 << i
            arc = 1 << (6*last+i)
            if used & bit or not graph & arc:
                continue
            parity = odd ^ bool(negative & arc)
            (neg if parity else pos)[used ^ (1 << k)][k] |= bit
            trace(k, i, used | bit, parity)

    for k in range(n):
        trace(k,k,1 << k,False)
    for i in range(n):
        for s in range(full+1):
            if s >> i & 1:
                for k in range(n):
                    pos[s][k] |= pos[s ^ (1 << i)][k]
                    neg[s][k] |= neg[s ^ (1 << i)][k]
    # For each source coordinate use either its density or its external
    # growth in an expansion at a feasible support.
    status = []
    for k in range(n):
        ip = im = ep = em = 0
        for s in range(full):
            for i in range(n):
                bit = 1 << (s*n+i)
                if s >> i & 1:
                    continue
                if k == i:
                    ip |= bit
                    ep |= bit
                elif s >> k & 1:
                    if pos[s][k] >> i & 1:
                        ip |= bit
                    if neg[s][k] >> i & 1:
                        im |= bit
                else:
                    if pos[s][k] >> i & 1:
                        em |= bit
                    if neg[s][k] >> i & 1:
                        ep |= bit
        status.append([(ip|im,ip|im,0), (im,ip,ip), (ip,im,0), (em,ep,ep)])

    @lru_cache(None)
    def forced(anchor, enter, leave):
        p = m = strict = 0
        for k in range(n):
            state = 3 if anchor >> k & 1 else 1 if enter >> k & 1 else 2 if leave >> k & 1 else 0
            x,y,z = status[k][state]
            p |= x
            m |= y
            strict |= z
        return ~p & strict, ~m

    resident = [sum(1 << ((s ^ (1 << i))*n+i) for i in range(n) if s >> i & 1)
                for s in range(full+1)]
    fp0,fn0 = forced(full,0,0)
    @lru_cache(None)
    def direction(s,t,i):
        h,diff = s & t,s ^ t
        if h >> i & 1:
            return 0
        rise = fall = False
        for j in range(n):
            if not diff >> j & 1:
                continue
            p = i != j and bool(pos[h][j] & (1 << i))
            m = i == j or bool(neg[h][j] & (1 << i))
            if t >> j & 1:
                rise |= p
                fall |= m
            else:
                rise |= m
                fall |= p
        return 2 if rise and fall else int(rise)-int(fall)

    @lru_cache(None)
    def pair(s,t):
        diff = s ^ t
        positive = nonpositive = 0
        for i in range(n):
            bit = 1 << i
            if not diff & bit:
                continue
            change = direction(s,t,i)
            if change == 2:
                continue
            index = ((t if s & bit else s)*n+i)
            if (change > 0 if s & bit else change < 0):
                positive |= 1 << index
            else:
                nonpositive |= 1 << index
        return positive, nonpositive

    fixed = {}
    for s in range(1,full):
        a,b = pair(0,s)
        c,d = pair(s,full)
        fixed[s] = a|c, b|d
    edges = [[] for _ in range(full)]
    required = {}
    for s in range(1,full):
        for t in range(1,full):
            gain, loss = t & ~s, s & ~t
            if not gain:
                continue
            p = resident[s] | resident[t] | sum(1 << (s*n+i) for i in range(n) if gain >> i & 1)
            m = sum(1 << (t*n+i) for i in range(n) if loss >> i & 1)
            a,b = forced(s,t & ~s,0)
            c,d = forced(t,0,s & ~t)
            u,v = pair(s,t)
            if not (p | resident[full] | fp0 | a | c | u | fixed[s][0] | fixed[t][0]) & (m | fn0 | b | d | v | fixed[s][1] | fixed[t][1]):
                edges[s].append(t)
                required[s,t] = p,m
    reach = [set(ts) | {s} for s,ts in enumerate(edges)]
    for k in range(1,full):
        for s in range(1,full):
            if k in reach[s]:
                reach[s] |= reach[k]
    edges = [[t for t in ts if s in reach[t]] for s,ts in enumerate(edges)]
    visits = 0

    def inconsistent(p,m):
        while True:
            np,nm = p,m
            feasible = [s for s in range(full+1) if resident[s] & ~p == 0]
            for index,s in enumerate(feasible):
                enter = sum(1 << i for i in range(n) if not s >> i & 1 and p >> (s*n+i) & 1)
                leave = sum(1 << i for i in range(n) if not s >> i & 1 and m >> (s*n+i) & 1)
                a,b = forced(s,enter,leave)
                np |= a
                nm |= b
                for t in feasible[:index]:
                    a,b = pair(s,t)
                    np |= a
                    nm |= b
            if np & nm:
                return True
            for i in range(n):
                known_p = {s for s in feasible if np >> (s*n+i) & 1}
                known_m = {s for s in feasible if s >> i & 1 or nm >> (s*n+i) & 1}
                ordered = {s:{t for t in feasible if t != s and direction(s,t,i) in (0,1)}
                           for s in feasible}
                strict = {s:{t for t in feasible if t != s and direction(s,t,i) == 1} for s in feasible}
                for k in feasible:
                    for s in feasible:
                        if k in ordered[s]:
                            ordered[s] |= ordered[k]
                for s in feasible:
                    if ordered[s] & known_m:
                        if s in known_p:
                            return True
                        if not s >> i & 1:
                            nm |= 1 << (s*n+i)
                    if s in known_p:
                        for t in ordered[s]:
                            if not t >> i & 1:
                                np |= 1 << (t*n+i)
                    if any(s in ordered[t] for t in strict[s]):
                        return True
            if np & nm:
                return True
            if np == p and nm == m:
                return False
            p,m = np,nm

    def search(start, second, prev, s, used, depth, rp, rn, fp, fn):
        nonlocal visits
        visits += 1
        if visits > limit:
            return True
        for t in edges[s]:
            if t < start or (t != start and used >> t & 1) or prev & t & ~s:
                continue
            if t == start and (depth < 3 or s & second & ~start):
                continue
            p,m = required[s,t]
            a,b = forced(s,t & ~s,prev & ~s)
            c,d = forced(t,(second & ~t) if t == start else 0,s & ~t)
            np,nn,nfp,nfn = rp|p,rn|m,fp|a|c,fn|b|d
            if t != start:
                other = used
                nfp |= fixed[t][0]
                nfn |= fixed[t][1]
                while other:
                    low = other & -other
                    other ^= low
                    up, un = pair(t,low.bit_length()-1)
                    nfp |= up
                    nfn |= un
            if (np | nfp) & (nn | nfn):
                continue
            if t == start:
                if not inconsistent(np|nfp, nn|nfn):
                    return True
            elif search(start,t if depth == 1 else second,s,t,used | (1 << t),
                        depth+1,np,nn,nfp,nfn):
                return True
        return False

    return not any(search(s,0,0,s,1 << s,1,resident[full],0,fp0|fixed[s][0],fn0|fixed[s][1])
                   for s in range(1,full))


def certifies(rows):
    return certifies_masks(len(rows), *canonical_masks(rows))
