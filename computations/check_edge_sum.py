import random, math, itertools
def R(adj):
    d={v:len(adj[v]) for v in adj}
    return sum(1/math.sqrt(d[u]*d[v]) for u in adj for v in adj[u] if u<v)
random.seed(1)
worst=0
for trial in range(400):
    n=random.randint(5,10)
    # random bridgeless-ish core with min degree>=3: start from cycle + random chords
    while True:
        adj={i:set() for i in range(n)}
        for i in range(n): adj[i].add((i+1)%n); adj[(i+1)%n].add(i)
        for _ in range(random.randint(n,3*n)):
            a,b=random.sample(range(n),2); adj[a].add(b); adj[b].add(a)
        if min(len(adj[v]) for v in adj)>=3: break
    core=list(range(n)); S=[v for v in core if random.random()<0.5]
    G={v:set(adj[v]) for v in adj}
    k=n
    for s in S: G[s].add(k); G[k]={s}; k+=1
    a={v:len(G[v]) for v in G}
    eps={v:(1 if v in S else 0) for v in core}
    base=R(G)
    lhs=0
    for u in core:
        for v in adj[u]:
            if u<v:
                H={x:set(G[x]) for x in G}; H[u].discard(v); H[v].discard(u)
                lhs+=R(H)-base
    t=lambda x: math.sqrt(x/(x-1))-1
    rhs=sum((1/math.sqrt(a[u]*a[v]))*(-1+(a[u]-1-eps[u])*t(a[u])+(a[v]-1-eps[v])*t(a[v])) for u in core for v in adj[u] if u<v)
    rhs+=sum((a[s]-1)*t(a[s])/math.sqrt(a[s]) for s in S)
    worst=max(worst,abs(lhs-rhs))
print("max |identity error| over 400 random graphs:",worst)
