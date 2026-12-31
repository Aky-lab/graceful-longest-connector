"""Direct checks of the one-edge joins in polynomial alpha seed."""
from collections import Counter
from dataclasses import dataclass
from random import Random

from verify_alpha_tail_merge import indices

hits=Counter()
rng=Random(100223)


def layout(k):
    assert k>=4 and k%4==0
    R=2*k+3
    adj={}
    def edge(a,b):
        adj.setdefault(a,[]).append(b)
        adj.setdefault(b,[]).append(a)
    edge(0,1)
    edge(1,2)
    edge(3,R-1)
    edge(3,R+1)
    for r in range(4,R+1):
        edge(r,r+R-2)
    a,b=R+2,2*R-2
    centres=[]
    while a<b:
        edge(a,b)
        centres.append((a+b-1)//2)
        for i in range(a+1,b):
            edge(i,i+b-a)
        a,b=b+1,b+b-a-1
    assert b==k*k+3*k+4
    for i in range(2,k+2):
        j=mate(i)
        edge(2*i+1,2*(2*j-i))
    row=[0]
    while row[-1]!=4:
        f=[v for v in adj[row[-1]] if len(row)<2 or v!=row[-2]]
        assert len(f)==1
        row.append(f[0])
        assert len(row)<=b+1
    assert sorted(row)==list(range(b+1))
    spokes=list(range(2,k+2))
    link=[]
    door=[]
    for a,z in zip(row,row[1:]):
        if 5<=z<=R and z%2:
            i=z//2
            assert a==2*(2*mate(i)-i)
            door.append(i)
        else:
            assert (z+a)%2
            link.append((z+a-1)//2)
    assert sorted(link+spokes)==list(range(b))
    assert sorted(door)==spokes
    q=k//4
    assert door==[x for h in range(q) for x in (4*h+3,k-4*h-2)]+[
        x for h in range(q) for x in (k-4*h,4*h+5)]
    return row,centres


def mate(i):
    return i-1 if i%2 else i+1


@dataclass
class Forest:
    # Vertices in the two bands U,V. The detached path starts on V.
    L:int
    H:int
    core:list
    edges:list
    w:int
    tail:list
    missing:int

    def params(self):
        return (self.L,self.H,self.core[self.w][1],self.tail[0][1],
                self.L-1-self.tail[-1][1],self.missing)


def path(l,h,side,e):
    return [(side^(i%2),l+x) for i,x in enumerate(indices(h,False,e))]


def shift(vertices,x,y):
    return [(s,i+(y if s else x)) for s,i in vertices]


def sample(kind,n):
    if kind=="leaf":return Forest(1,2,[(1,0)],[],0,[(1,1),(0,0)],0)
    if kind=="star":
        # Centre low, n original leaves. Give the centre a two-edge tail.
        core=[(0,0)]+[(1,i) for i in range(n)]
        return Forest(2,n+1,core,[(0,i) for i in range(1,n+1)],
                      rng.randint(1,n),[(1,n),(0,1)],n)
    if kind=="opposite":
        # Centre high, base a low leaf. Tail of length two.
        core=[(1,0)]+[(0,i) for i in range(n)]
        return Forest(n+1,2,core,[(0,i) for i in range(1,n+1)],
                      0,[(1,1),(0,n)],n)
    a=path(0,n,1,rng.randrange(n))
    w=rng.choice(list(range(0,2*n-2,2)))
    return Forest(n,n,a[:-2],[(i,i+1) for i in range(len(a)-3)],
                  w,a[-2:],a[-3][1]+a[-2][1])


def literal(f,t,a,width):
    l,h,w,v,y,d=f.params()
    assert a>=l+h
    assert f.tail[0][0]==1 and f.tail[-1][0]==0 and f.core[f.w][0]==1
    tail=shift(f.tail,a,a)+path(0,a,1,a-l+y)
    l+=a
    h+=a
    d+=2*a
    y+=a
    r=d+y+2-l
    assert r>y
    tail+=shift(path(0,r,1,y),l,h)
    l+=r
    h+=r
    tail=shift(tail,t,t)+path(0,t,1,t-1)
    s=width-t-l
    assert s>t+l-1
    tail+=shift(path(0,s,1,t+l-1),t+l,t+h)
    core=shift(f.core,t+a,t+a)
    assert tail[0]==(1,t+a+v)
    assert tail[-1]==(0,width-1-(t+l-1))
    assert core[f.w]==(1,t+a+w)
    return Forest(width,width+h-l,core,f.edges,f.w,tail,2*t-1)


def plan(k,blocks,ports,B,W):
    R=2*k+3
    row,centres=layout(k)
    T=len(row)-1
    assert B%(4*k)==0
    def active(b):
        return b%2==1 and 5<=b<=R
    # Keep offsets relative to the uniform grid.
    diff=[0]
    for b in range(1,T+1):
        delta=0
        if active(b):
            l,h,*_=blocks[b//2]
            delta=h-l
        diff.append(diff[-1]+delta)
    def kink(j):
        return B//k*(max(0,j-R-1-k//2)+max(0,j-R-1-3*k//2))
    L=[i*W+(B if i else 0)+kink(i) for i in range(T+1)]
    H=[x+y for x,y in zip(L,diff)]
    a=3*B//4
    prefix={}
    tip={}
    for i,f in blocks.items():
        l,h,w,v,y,d=f
        e=ports[i]+L[i]+H[i]-H[2*i]
        prefix[i]=t=e-w-a
        assert t>=1 and a>=l+h
        tip[i]=t+d+y+3*a+1
    def demand(i):
        # The link into i uses the missing sum of j.
        j=mate(i)
        t=2*(2*j-i)
        return (L[t]+H[2*i]+prefix[i]+a+blocks[i][3]
                -L[2*j]-H[2*j]-2*prefix[j])
    first=demand(3)
    owner={}
    last={}
    total={}
    actual={}
    def run(check):
        u=0
        e=first
        for b,z in zip(row,row[1:]):
            if active(z):
                i=z//2
                actual[u]=e
                last[u]=demand(i)
                if check:assert e==last[u]
                u=i
                e=tip[i]
                if check:
                    assert prefix[i]*2+2*(e-prefix[i]+1)<=L[z]-L[z-1]
            else:
                j=(b+z-1)//2
                e+=L[j]+H[j]-L[b]-H[z-1]
                if check:assert 0<=e<L[z]-L[z-1]
                else:
                    total[u]=total.get(u,0)+kink(b)+kink(z-1)-2*kink(j)
            owner[z]=u
        actual[u]=e
        last[u]=B//2
        if check:assert e==last[u]
    run(False)
    assert all(total[i]==2*B for i in blocks)
    assert last[0]==actual[0]==first
    centre=k//2+1
    assert owner[T]==centre
    def alter(i,p):
        H[i]+=p
        L[i]+=p
    # The first k consecutive ramp blocks meet all routes once.
    assert sorted(owner[j] for j in range(R+2,R+2+k))==sorted(blocks)
    run(False)
    parity={i:(last[i]-actual[i])%2 for i in blocks}
    for j in range(R+2,R+1+k):
        u,v=owner[j],owner[j+1]
        if parity[u]:
            alter(j,1)
            parity[v]^=1
    run(False)
    for j in centres[:-1]:
        assert owner[j]==owner[j+1]==centre
        u=owner[nextnode(row,j)]
        assert u!=centre
        assert (last[u]-actual[u])%2==0
        alter(j,(last[u]-actual[u])//2)
    run(False)
    alter(T,actual[centre]-last[centre])
    run(True)
    hits["routes"]+=k
    hits["macro blocks"]+=T
    return row,L,H,prefix,first


def nextnode(row,j):
    return next(v for u,v in zip(row,row[1:]) if (u+v-1)//2==j and (u+v)%2)

def full(k,examples,B,W):
    blocks={i:f.params() for i,f in examples.items()}
    ports={i:rng.choice([0,2,4]) for i in blocks}
    row,L,H,pref,y=plan(k,blocks,ports,B,W)
    # Centre is an even path with a positive tail. Raise its tip rank
    # to y by an inverted even extension.
    center=path(0,7,1,1)
    center=shift(center,y-1,y-1)+path(0,y-1,1,y-7)
    assert center[-1]==(0,5)
    c=7+y-1
    N=2*c+L[-1]+H[-1]
    seen=bytearray(N)
    lengths=bytearray(N)
    def visit(z):
        s,t=z
        assert 0<=t<c+(H[-1] if s else L[-1])
        seen[c+t if s else c-1-t]+=1
    def edge(z,b):
        assert z[0]!=b[0]
        lengths[z[1]+b[1]+1]+=1
    last=None
    def extend(part):
        nonlocal last
        for z in part:
            visit(z)
            if last is not None:edge(last,z)
            last=z
    extend(center)
    for u,b in zip(row,row[1:]):
        l=c+L[b-1]
        h=c+H[b-1]
        width=L[b]-L[b-1]
        if b%2==1 and 5<=b<=2*k+3:
            i=b//2
            d=literal(examples[i],pref[i],3*B//4,width)
            assert d.H==H[b]-H[b-1]
            core=shift(d.core,l,h)
            for z in core:visit(z)
            for x,v in d.edges:edge(core[x],core[v])
            host=(0,c-1-ports[i])
            assert host in center[:12]
            edge(host,core[d.w])
            extend(shift(d.tail,l,h))
        else:
            assert width==H[b]-H[b-1]
            j=(u+b-1)//2
            entry=2*c+L[j]+H[j]-1-last[1]-h
            extend(shift(path(0,width,1,entry),l,h))
    assert min(seen)==max(seen)==1
    assert lengths[0]==0 and max(lengths)==min(lengths[1:])==1
    hits["literal assemblies"]+=1
    hits["vertices"]+=N


def test():
    for k in list(range(4,49,4))+[64,100,200]:
        for K in (100,10**40):
            blocks={i:tuple(rng.randint(0,K//4) for _ in range(6))
                    for i in range(2,k+2)}
            ports={i:rng.randint(0,K) for i in blocks}
            B=10000*k**6*K
            plan(k,blocks,ports,B,100*k*B)
    for k in (4,8):
        for kind in ("leaf","star","opposite","path","mixed"):
            f={i:sample(kind if kind!="mixed" else rng.choice(
                ["leaf","star","opposite","path"]),rng.randint(2,5))
               for i in range(2,k+2)}
            B=16*k
            W=12*B
            while True:
                # Select compact proof parameters that meet all exact tests.
                blocks={i:c.params() for i,c in f.items()}
                try:
                    plan(k,blocks,{i:2 for i in f},B,W)
                    if B>=64*k:break
                except AssertionError:pass
                B*=2
                W*=2
                if B>20000:raise AssertionError
            full(k,f,B,W)
    print(hits)


if __name__=="__main__":
    test()
