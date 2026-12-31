"""Direct checks of parallel row closure, using integer arithmetic only."""
from random import Random
from collections import Counter, deque
from itertools import product
from verify_strided_returns import alpha, open_paths, advance

hits=Counter()
rng=Random(109123)


def map3(d,i,j):
    p=d//3
    return j+p*((i-j)*pow(p,-1,3)%3)


def cycle_word(d,abc):
    """Word on one point in each mod-3 class."""
    a,b,c=abc
    p=d//3
    step=(b-a)%3
    assert step and (c-b)%3==step
    shifts={x%3:x%p for x in abc}
    move=[map3(d,x%3,(x+shifts[x%3])%p) for x in range(d)]
    tr=[map3(d,(x+step)%3,0) if x%p==0 else x for x in range(d)]
    return [[move.index(x) for x in range(d)],tr,move]


def triple_word(d,abc):
    # Include one representative of any missing class.
    S=set(abc)
    for i in range(3):
        if not any(j%3==i for j in S):
            S.add(map3(d,i,0))
    start=tuple(sorted(S))
    a,b,c=abc
    end=tuple({a:b,b:c,c:a}.get(x,x) for x in start)
    steps=[]
    for q in product(*[[x for x in S if x%3==i] for i in range(3)]):
        for h in (q,q[::-1]):
            u,v,w=h
            steps.append((h,{u:v,v:w,w:u}))
    paths={start:[]}
    todo=deque([start])
    while todo:
        t=todo.popleft()
        if t==end:
            return sum((cycle_word(d,z) for z in paths[t]),[])
        for h,f in steps:
            y=tuple(f.get(x,x) for x in t)
            if y not in paths:
                todo.append(y)
                paths[y]=paths[t]+[h]
    raise AssertionError


def odd_perm(d):
    # Multiply the Z/5 coordinate by 2 on one CRT fibre only.
    v=d//5
    return [v*(2*(x//v)%5) if x%v==0 else x for x in range(d)]


def perm_word(target):
    d=len(target)
    pos=list(range(d))
    word=[]
    def use(w):
        word.extend(w)
        for t in w:
            pos[:]=[t[x] for x in pos]
    if sum(a>b for i,a in enumerate(target) for b in target[i+1:])%2:
        use([odd_perm(d)])
    for i,b in enumerate(target):
        a=pos[i]
        if a==b:continue
        c=next(x for x in pos[i+1:] if x!=b)
        use(triple_word(d,(a,b,c)))
    assert pos==target
    return word


class Router:
    def __init__(self,a):
        self.d=len(a)
        self.index=list(range(self.d))
        self.start=a[:]
        self.a=a[:]
        self.plan=[]
        self.taken=[0]*self.d
        self.origin=0
        self.order=0

    def go(self,perm,u=0):
        d=self.d
        prev=self.a
        new=[None]*d
        g=[]
        for i,j in enumerate(perm):
            z=((i+j)*((d+1)//2))%d
            g.append(z)
            new[(j-u)%d]=prev[i]+(2*z-i-j)//d
        assert sorted(g)==sorted(perm)==list(range(d))
        assert min(new)>=0 and sum(new)==sum(prev)
        h=max(new)+1
        self.a=new
        entry=[new[(j-u)%d] for j in perm]
        self.plan.append((perm,u,h,entry))
        self.origin=(self.origin+u)%(2*d)
        self.order+=d*h+u
        for i,r in enumerate(self.index):
            j=perm[r]
            self.taken[i]+=h+(j<u)
            self.index[i]=(j-u)%d

    def rotate(self,u):
        if u:self.go(list(range(self.d)),u)

    def pay(self,r,n):
        if n==0:return
        d=self.d
        assert self.a[r]>=n
        self.rotate((r+1)%d)
        for _ in range(n):
            self.go([(i+2)%d for i in range(d)],2)
        self.rotate(d-1-r)

    def route(self,word,target,zero=False):
        d=self.d
        if word or zero:
            # First concentrate at d-1, then send a common buffer around.
            for i in range(d-2,-1,-1):self.pay(i,self.a[i])
            b=len(word)
            assert self.a[-1]>=b*d
            for i in range(d-1,0,-1):self.pay(i,i*b)
            for p in word:self.go(p)
        if zero:
            for i in range(d-1,0,-1):self.pay(i,self.a[i])
        else:
            for i in range(d-2,-1,-1):self.pay(i,self.a[i])
        if self.origin>=d:self.rotate(d)
        assert self.index==target
        assert self.order==sum(self.taken)
        assert self.a==([sum(self.start)]+[0]*(d-1) if zero else [0]*(d-1)+[sum(self.start)])
        if self.origin:return
        for i,r in enumerate(target):
            assert (self.taken[i]+r-i-self.a[r]+self.start[i]-self.order//d)%2==0
        hits["seams"]+=len(self.plan)


def test_group():
    for d in (15,105,165):
        for _ in range(5):
            p=list(range(d))
            rng.shuffle(p)
            a=perm_word(p)
            assert len(a)<100*d
            for f in a:
                assert len({(i+j)%d for i,j in enumerate(f)})==d
            hits["permutations"]+=1
    for _ in range(4):
        d=15
        t=list(range(d))
        rng.shuffle(t)
        word=perm_word(t)
        r=Router([0]*(d-1)+[len(word)*d])
        r.route(word,t)
        a=(-r.origin*pow(2,-1,d))%d
        r=Router([(-a)%d,a]+[0]*(d-3)+[len(word)*d])
        r.route(word,t)
        assert not r.origin
        hits["routed permutations"]+=1


def test_seams():
    for d in (3,5,7,9,15,105):
        for _ in range(80):
            if d%3==0 and (d//3)%3 and d>=15:
                perm=rng.choice(cycle_word(d,[0,4,8])+[odd_perm(d)])
            else:
                x=rng.randrange(d)
                perm=[(j+x)%d for j in range(d)]
            a=[rng.randint(1,9) for _ in range(d)]
            k=Router(a)
            u=rng.randrange(d)
            k.go(perm,u)
            _,_,h,entry=k.plan[0]
            N=h*d+u
            vs=[]
            sums=[]
            for i,j in enumerate(perm):
                z=alpha(0,h+(j<u),0,entry[i])
                p=[(1,i-d*(a[i]+1))]+[(s,j+d*v) for s,v in z]
                vs+=p[1:]
                sums.extend(x+y for (_,x),(_,y) in zip(p,p[1:]))
                assert p[-1][1]==N-d+k.index[i]-d*k.a[k.index[i]]
            assert sorted(vs)==[(s,x) for s in range(2) for x in range(N)]
            # Compare to unchanged grid rows of lengths h+[j<u].
            assert sorted(sums)==sorted(2*j+d*t for j in range(d)
                                         for t in range(-1,2*(h+(j<u))-1))
            hits["literal seams"]+=1

def full(d,target,word,tail,x0=0,router=Router):
    a=d//2
    F,rows=open_paths(a)
    X=F+d*x0
    k=2*((X+2*F)//(2*d)+1)
    s=(k+1)*d-1-2*F
    origin=s+F
    m=X+d*(a+1)
    old=[]
    for gap in range(m,0,-1):
        u=m-gap
        lo=u if u<X else u-(u-X)//d
        old.append((lo,lo+gap))
    marks=old[X::d]
    assert len({z for p in old for z in p})==m+1
    assert len(marks)==a+1 and marks[0]==(X,m)
    oldset=set(old)-set(marks)
    data=[]
    slack=[0]*d
    slack[0]=x0
    for j,(l,r) in enumerate(marks[1:],1):
        assert (l+origin+j)%d==(r+origin+j)%d==d-1
        x,y=(l+origin+j)//d,(r+origin+j)//d
        z=1+(d*len(word)//2 if j==1 else 0)
        slack[j]=2*(z+y)
        data.append((x,y,z))
    R=router(slack)
    R.route(word,target,True)
    if R.origin:
        adj=(-R.origin*pow(4,-1,d))%d
        terms=[adj] if a==1 else [(-adj)%d,adj]
        for i,t in enumerate(terms):
            slack[i+1]+=2*t
            x,y,z=data[i]
            data[i]=(x,y,z+t)
        R=router(slack)
        R.route(word,target,True)
    assert not R.origin
    h0=max(2*(z+y)+2*z+y+1 for x,y,z in data)
    h=h0+R.order//d
    delta=sum(slack)-k-x0
    y0=(m+origin)//d
    H=max(30,3*h+5,4*(delta+y0+4))+tail//2
    A=4*H//5
    A+=(A+y0+1)%2
    B=H+k+x0+delta//2+1
    C=(A+2*H+y0+1)//2
    w=2*H-tail
    assert w+tail-C>h+sum(slack)
    M=s+2*F+d*(w+tail-1)+1
    N=2*M+m
    def rank(side,t):
        return M-1-t if not side else M+m+1+t
    def rank2(side,v):
        return rank(side,M-1-v)
    def conv(start,r,p):
        return [rank(side,origin+start+r+d*j) for side,j in p]
    pieces=[[] for _ in range(d)]
    xpaths={}
    for j,(x,y,z) in enumerate(data,1):
        length=2*z+y
        left=alpha(0,z,1,0)+alpha(z,z+y,0,y-x-1)
        assert left[-1]==(1,2*z+x)
        xpaths[j]=conv(0,j,left)[::-1]
        pieces[j]=conv(0,j,alpha(length,h0-length,1,length+y))
        pieces[d-j]=conv(0,d-j,alpha(0,h0,0,0))
    pieces[0]=conv(0,0,alpha(0,h0,1,x0))
    starts=list(range(d))
    end=h0*d
    for step in R.plan:
        p,u,L,e=step[:4]
        for i,r in enumerate(starts):
            j=p[r]
            off=0
            if len(step)>4:
                first,old=step[4:]
                pieces[i].extend(conv(end,r,alpha(0,first[r],int(i<=a),old[r])))
                off=first[j]
            pieces[i].extend(conv(end,j,alpha(off,L+(j<u)-off,int(i<=a),e[r])))
            starts[i]=(j-u)%d
        end+=L*d+u
    assert end==h*d and starts==target
    for i,r in enumerate(starts):
        size=w-h-1 if i else w+tail-h-C
        pieces[i].extend(conv(end,r,alpha(0,size,int(i<=a),R.a[r])))
    def outer(l,w,e):
        return [rank2(side,F+d*t) for side,t in alpha(l,w,1,e)]
    central=[rank(side,t) for side,t in alpha(0,s,1,X)]
    central+=pieces[0]+outer(0,A,2*A-1-C-delta-k-x0)
    central+=outer(B,C-B,B-1-(C+k+delta+x0-A))
    central+=outer(A,B-A,2*C-1-w-tail-y0-A)[::-1]
    central=[M+X]+central+[M+m]
    paths=[central]
    def orient(row,r):
        return row if row[0][1]==F-d+r else [(1-side,x) for side,x in reversed(row)]
    for i in range(1,a+1):
        l,r=marks[i]
        left=d-target[d-i]
        right=d-target[i]
        assert left+right==d
        low=[rank(side,s+x) for side,x in orient(rows[i-1],i)]
        row=orient(rows[min(left,right)-1],left)
        ret=[rank2(side,x) for side,x in advance(row,d,tail)]
        paths.append([M+l]+xpaths[i]+low+pieces[d-i]+ret+pieces[i][::-1]+[M+r])
        assert (len(paths[-1])-2)%4==0
    assert (len(central)-2)%4==0
    used=bytearray(N+1)
    used[M:M+m+1]=bytes([1])*(m+1)
    lengths=bytearray(N+1)
    for x,y in oldset:lengths[y-x]+=1
    for p in paths:
        for x in p[1:-1]:used[x]+=1
        for x,y in zip(p,p[1:]):lengths[abs(x-y)]+=1
    assert min(used)==max(used)==1
    assert lengths[0]==0 and min(lengths[1:])==max(lengths)==1
    hits["full trees"]+=1
    hits["vertices"]+=N+1
    return N


def test_full():
    for d in (3,5,7):
        for tail in (2,18):
            full(d,list(range(d)),[],tail)
    full(7,[(i*2)%7 for i in range(7)],[[(i*2)%7 for i in range(7)]],10)
    full(3,[0,1,2],[],14,x0=1)
    full(5,[0,1,2,3,4],[],6,x0=2)


if __name__=="__main__":
    test_seams()
    test_full()
    test_group()
    print(hits)
