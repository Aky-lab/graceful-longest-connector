"""Direct graph switches and integer checks for paired turns."""
from collections import Counter
from random import Random
from verify_strided_returns import advance, layer, open_paths, plan, pilot

counts=Counter()
rng=Random(892735)


def group(q,s):
    D=3*q
    return [min(r,D-r) for r in (s,s+q,s+2*q)]


def oriented(q,m,s):
    D=3*q
    F,rows=open_paths(D//2)
    for r in (s,s+q,s+2*q):
        j=min(r,D-r)-1
        if rows[j][0][1]+D!=F+r:
            rows[j]=[(1-t,x) for t,x in reversed(rows[j])]
        assert rows[j][0][1]+D==F+r
    return F,[advance(row,D,m) for row in rows]


def join(adj,a,b):
    adj.setdefault(a,[]).append(b)
    adj.setdefault(b,[]).append(a)


def walk(adj,z,t):
    p=[z]
    while z!=t:
        nxt=[x for x in adj[z] if len(p)<2 or x!=p[-2]]
        assert len(nxt)==1
        z=nxt[0]
        p.append(z)
        assert len(p)<=len(adj)
    return p


def patch(adj,q,s,F,t,u,rank):
    for r,side,h in [(s,0,t),(q-s,1,u)]:
        def edge(i,j):
            base=F+r+3*q*h
            return rank(side,base+q*i),rank(side^1,base+q*j)
        for i,j in [(0,3),(1,4),(2,2)]:
            a,b=edge(i,j)
            adj[a].remove(b)
            adj[b].remove(a)
        for i,j in [(0,4),(1,2),(2,3)]:
            join(adj,*edge(i,j))


def trace_group(q,s,m,t,u):
    F,rows=oriented(q,m,s)
    A,B,C=[j-1 for j in group(q,s)]
    a,b,c=rows[A],rows[B],rows[C]
    adj={}
    for row in (a,b,c):
        for x,y in zip(row,row[1:]):join(adj,x,y)
    patch(adj,q,s,F,t,u,lambda i,j:(i,j))
    U=walk(adj,a[0],c[0])
    V=walk(adj,a[-1],c[-1])
    Z=walk(adj,b[0],b[-1])
    assert len(U)==4*(m-t)-3 and len(V)==4*(m-u)-3
    assert sorted(U+V+Z)==sorted(a+b+c)
    for flip in range(2):
        # Attach cuts in the same orientation along one old chain.
        left,right=[(a[flip-1],c[flip-1]),(a[-flip],c[-flip])]
        join(adj,left[1],(-1,0))
        join(adj,right[0],(-1,0))
        whole=walk(adj,left[0],right[1])
        assert sorted(whole)==sorted(U+V+[(-1,0)])
        for end in (left[1],right[0]):adj[end].remove((-1,0))
        del adj[-1,0]
    counts['paired turns']+=1


def full_graph():
    # The old chain is 0--7--5--10 and its two selected edges are ascending.
    # Layer indices 1 and 2 have strides 7,5. Layer 4 gets the three beginnings.
    a=4
    D=9
    old=[(0,j) for j in (1,3,4,6,7,8,9,11,12)]+[(7,5),(5,10),(2,12)]
    assert sorted(abs(i-j) for i,j in old)==list(range(1,13))
    choices=[(0,9),(0,7),(5,10),(0,3),(0,1)]
    layers=[]
    P=0
    for j in range(4,-1,-1):
        l=D-2*j
        i,v=choices[j]
        assert (P+i)%l==(P+v)%l==0
        x=(P+i)//l
        H=max(x+1,8)
        while True:
            if j and (P+2*H*l+l-1)%(l+2):
                H+=1
                continue
            A=(2*H+3*x+2)//3+3
            A+=(A+x+2)%2
            cuts=plan(x,x+1,H,bool(j),1,A)
            if cuts:break
            H+=1
        layers.insert(0,(l,cuts,x))
        P+=l*2*H+(l-1 if j else 0)
    m=layers[0][1][-1]
    F,rows=oriented(3,m,1)
    G=F
    W=P+a*(a+1)
    N=12+2*W
    def rank(side,i):return N-i if side else i
    saved=[]
    for j,(l,cuts,x) in enumerate(layers):
        ret=None
        if j:
            r=rows.pop(0)
            rows=[advance(row,l,1) for row in rows]
            G+=l-1
            ret=[(s,(i-G)//l) for s,i in (r[0],r[-1])]
        local=layer(x,x+1,cuts,ret)
        if j and local.index(ret[1])<local.index(ret[0]):
            ret=ret[::-1]
            r=r[::-1]
        path=[]
        for s,i in local:
            if i>=0:path.append(rank(s,G+l*i))
            elif (s,i)==ret[0]:path.extend(rank(b,z) for b,z in r)
            else:assert (s,i)==ret[1]
        assert (path[0]-W,path[-1]-W)==choices[j]
        saved.append(path)
        if j:rows=[advance(row,l,cuts[-1]) for row in rows]
        G+=l*cuts[-1]
    assert G==W
    # Trace the entire tree again after each pair of switches.
    for t,u in [(0,0),(m-2,m-2),(1,m-2),(m//4,2*m//3)]:
        adj={}
        for path in saved:
            for x,y in zip(path,path[1:]):join(adj,x,y)
        join(adj,W+7,W+5)
        patch(adj,3,1,F,t,u,rank)
        new=[walk(adj,W+i,W)[::-1] for i in [9,10,3,1]]
        assert new[1].index(W+5)<new[1].index(W+7)
        c=2*(m-t)+2*(m-u)-3
        assert (len(saved[1])+len(saved[2])-len(new[1]))==2*(4*m+2+4-c)
        assert len(new[3])-len(saved[4])==2*(4*m+2+4-c)
        vertices=bytearray(N+1)
        lengths=bytearray(N+1)
        for i in range(13):
            if i not in (7,5):vertices[W+i]+=1
        for path in new:
            for z in path[1:-1]:vertices[z]+=1
            for z,y in zip(path,path[1:]):lengths[abs(z-y)]+=1
        for x,y in old:
            if (x,y) not in choices and (x,y)!=(7,5):
                lengths[abs(x-y)]+=1
        assert min(vertices)==max(vertices)==1
        assert min(lengths[1:])==max(lengths)==1
        counts["switched trees"]+=1
        counts["literal vertices"]+=N+1

def allocation(L,p,n):
    k=len(L)
    D=100*k+1
    while D%6!=3:D+=1
    q=D//3
    a=D//2
    assert D<=203*p and a+1<=102*p and k<=2*p
    S=sum(L)
    theta=[D*x for x in L]  # weights in units of 1/S
    heavy=[i for i in range(k) if theta[i]>=20*S]
    light=[i for i in range(k) if i not in heavy]
    root=heavy[0]
    parent={v:u for u,v in zip(heavy,heavy[1:])}
    space=[i for i in heavy for _ in range(theta[i]//(12*S))]
    for i in light:parent[i]=space.pop()
    order=(heavy+light)[1:][::-1]
    degree=Counter(parent.keys())+Counter(parent.values())
    z=theta[:]
    whole=[0]*k
    owner=[root]+[-1]*a
    switched={}
    for s,i in enumerate(order,1):
        assert z[i]>0 and s<=q//2
        whole[i]=max(0,(z[i]-S)//(2*S))
        beta=z[i]-2*S*whole[i]
        assert 0<beta<3*S
        if beta<S:assert i in light and not whole[i]
        z[parent[i]]-=6*S-beta
        A,B,C=group(q,s)
        for j,o in ((A,i),(B,parent[i]),(C,i)):
            assert owner[j]==-1
            owner[j]=o
            switched[j]=parent[i]
    whole[root],r=divmod(z[root]-S,2*S)
    assert r==0 and whole[root]>=0
    spare=[i for i in range(k) for _ in range(whole[i])]
    for j in range(1,a+1):
        if owner[j]<0:owner[j]=spare.pop()
    assert not spare
    b=[2*D+(l-2*degree[i]-2*D)%4 for i,l in enumerate(L)]
    # Include the single connector with a large admissible allowance.
    b[0]+=(1<<(300*p))*(n+1)
    M=n+sum(b)
    ls=list(range(D,0,-2))
    H=[]
    old=[]
    for j in range(a+1):
        old.append(M)
        H.append(1000*(M+D+10))
        M+=4*H[-1]
    assert M+20*D+10<=(1<<(1800*p))*(n+1)
    w=[0]*(a+1)
    P=0
    for j in range(a,0,-1):
        l=ls[j]
        w[j]=200*((P+M+l-1)//l+10)+(2*D-2 if j==a else 0)
        P+=l-1+l*w[j]
    W,r=divmod(S-M+n,2)
    assert not r and not W%2
    w[a]-=(P+a*(a+1)-W)%(2*D)
    P=0
    for j in range(a,-1,-1):
        l=ls[j]
        if j==0:
            w[0],r=divmod(W-P-a*(a+1),D)
            assert not r and not w[0]%2
        gap=(M-old[j]-4*H[j])//2
        _,_,(u,v)=pilot(0,D,old[j],D,l,(-P-gap)%l)
        x,r=divmod(P+gap+u,l)
        y,r2=divmod(P+gap+v,l)
        assert not r and not r2
        assert w[j]>=200*(y+10)
        assert plan(x,y,w[j]//2,bool(j))
        if j:P+=l-1+l*w[j]
        counts["checked layers"]+=1
    assert P+M+20*D+10<=(1<<(3000*p))*(n+1)
    m=w[0]
    # Use twice the costs to avoid half-integers in the fixed terms.
    fixed=b[:]
    tail=0
    for j,o in enumerate(owner):
        fixed[o]+=4*H[j]
        if j:
            fixed[switched.get(j,o)]+=4*j
            fixed[o]+=4*(j-1)+4*tail+2*w[j]
            tail+=w[j]
    assert sum(fixed)==S-2*D*m
    assert sum(fixed)<=2*(1<<(3100*p))*(n+1)
    # Solve directly by integer demands from the leaves upwards.
    want=[]
    for i in range(k):
        assert (L[i]-fixed[i])%2==0
        want.append((L[i]-fixed[i])//2-2*m*whole[i])
    for i in order:
        c=want[i]
        assert 5<=c<=4*m-3 and c%2
        h=(4*m-3-c)//2
        t=min(m-2,h)
        u=h-t
        assert 0<=u<=m-2
        assert 2*(m-t)+2*(m-u)-3==c
        want[parent[i]]-=6*m-c
        counts["exact shares"]+=1
    assert want[root]==m
    counts["target vectors"]+=1


if __name__=="__main__":
    for q in (3,5,7,9):
        for s in range(1,q//2+1):
            for m in range(2,12):
                for t in range(m-1):
                    for u in range(m-1):
                        trace_group(q,s,m,t,u)
    full_graph()
    for k in (1,2,3,6,9,16):
        p=max(2,(k+1)//2)
        n=1007
        minimum=(1<<(5000*p))*(n+1)
        for L in ([minimum+j for j in range(k)],
                  [minimum+rng.randrange(100) for _ in range(k-1)]+[minimum**2],
                  [minimum*2**(j*300)+j for j in range(k)],
                  [minimum*rng.randint(1,50)+rng.randrange(4) for j in range(k)]):
            allocation(L,p,n)
    print(dict(counts))
