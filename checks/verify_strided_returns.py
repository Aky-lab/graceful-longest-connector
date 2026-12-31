"""Direct checks of strided returns. Python standard library only."""
from collections import Counter
from random import Random
from verify_alpha_tail_merge import indices, seed, merge

count = Counter()
rng = Random(197482)


def alpha(b, w, side, e):
    return [(side ^ (i % 2), b + t) for i, t in enumerate(indices(w, False, e))]


def plan(x, y, H, extra, t=1, A=None):
    if A is None:
        A = 4*H//5
        A += (A+y+t) % 2
    assert (A+y+t) % 2 == 0
    B = H+x-extra+t
    C = (A+2*H+y+t)//2
    e, f = C+x-A-2*extra, 2*A-1-C-x
    if not (0 < A < B <= H+y-extra < C <= C+x < 2*H and
            A <= H+x-extra < B and 0 <= f < A and 0 <= e < A):
        return None
    if extra and (min(e, f) < 3 or e-f < 3):
        return None
    return [0,A,B,C,2*H]


def layer(x,y,cuts,ret=None):
    # ret is represented by its two negative endpoints and any interior data.
    _,A,B,C,w = cuts
    a = [(0,w+x)] + alpha(C,w-C,1,w-1-x-C)
    e = C+x-A-2*int(ret is not None)
    f = 2*A-1-C-x
    if ret is None:
        a += alpha(0,A,1,f)
    else:
        z = [(0,0),(1,1),(0,-1),(1,-2),(0,1),(1,2),(0,2),(1,0)]
        if (0,-1) not in [ret[0],ret[-1]]:
            z = [(s^1,i) for s,i in z][::-1]
            # After reversal this seed starts on U and ends on V.
            i = next(i for i,(_,u) in enumerate(z) if u<0)
        else:
            i = 2
        if ret[0] != z[i]:
            ret = ret[::-1]
        assert ret[0]==z[i] and ret[-1]==z[i+1]
        z = z[:i]+ret+z[i+2:]
        z += alpha(3,f,0,2)
        z = alpha(3+f,e,1,2+f)[::-1]+z
        assert z[0]==(0,e) and z[-1]==(1,f)
        a += z[::-1]
    assert a[-1]==(0,e)
    a += alpha(B,C-B,1,2*B-1-e-B)
    b = [(0,w+y)]+alpha(A,B-A,1,2*C-1-w-y-A)
    assert a[-1][1]-b[-1][1]==y-x
    return a+b[::-1]


def show_path(s,x,y,tup,delta):
    p = layer(x,y,s,tup)
    assert p[0]==(0,s[-1]+x) and p[-1]==(0,s[-1]+y)
    assert sorted((j,i) for i,j in p[1:-1] if j>=0)==[
        (j,i) for j in range(s[-1]) for i in [0,1]]
    sums = [j+l for (i,j),(k,l) in zip(p,p[1:]) if i!=k and max(j,l)>=0]
    assert sorted(sums)==list(range(-delta,2*s[-1]))
    count["block paths"] += 1


def pilot(x,y,M,D,l,r):
    H=1000*(M+D+10)
    N=M+4*H
    A=(N+1)*pow(2,-1,l)%l
    t=(2*(r-x)-A-2*H-y-1)%l+1
    A+=((79*H//100-A+l-1)//l)*l
    A+=l*((A+y+t)%2)
    assert 79*H<=100*A<=81*H and t<=y-x
    s=plan(x,y,H,False,t,A)
    assert s is not None
    u=s[3]+x
    v=N-2*A+1+u
    assert 0<=u<v<=N and u%l==v%l==r
    return H,s,(u,v)


def test_blocks():
    for x in range(7):
        for y in range(x+1,9):
            for q in (None, [(0,-1),(1,-2)], [(0,-2),(1,-1)]):
                for H in (100*(y+10),100*(y+10)+1):
                    t=y-x
                    A=79*H//100+1
                    A+=(A+y+t)%2
                    show_path(plan(x,y,H,bool(q),t,A),x,y,q,int(bool(q)))
    for l in (1,3,5,7):
        H,s,edge=pilot(0,l,7,7,l,2%l)
        p=layer(0,l,s)
        N=7+4*H
        a=[i if not b else N-i for b,i in p]
        assert edge in set(zip(a,a[1:]))
        assert sorted(abs(i-j) for i,j in zip(a,a[1:]))==[l]+list(range(8,N+1))
        count["literal preparations"]+=1


TILE = [[0,0,2,5,3,6,10,10],[1,5,13,11],[2,8,11,12],
        [3,1,4,7,7,6,9,13],[4,8,9,12,14,14]]
FIRST = [0,1,1,1,0]


def check_tile():
    tile=[[(FIRST[i]^(j%2),v) for j,v in enumerate(row)] for i,row in enumerate(TILE)]
    assert sorted(z for row in tile for z in row)==[(i,j) for i in range(2) for j in range(15)]
    for i,row in enumerate(tile):
        assert row[0]==(FIRST[i],i) and row[-1]==(1-FIRST[i],i+10)
    assert sorted(u+v for row in TILE for u,v in zip(row,row[1:]))==sorted(
        list(range(0,30,2))+list(range(5,24,2)))
    assert [len(row)//2-3 for row in tile]==[1,-1,-1,1,0]


def open_paths(a):
    # Store each path in alternating order from U to V.
    paths=[]
    F=0
    for b in range(1,a+1):
        for j,row in enumerate(paths):
            paths[j]=advance(row,2*b-1,1)
        paths.insert(0,[(0,F),(1,F),(0,F+2*b-1),(1,F+2*b-1)])
        F+=2*b
    return F,paths


def advance(row,l,w):
    i,j=row[0][1],row[-1][1]
    return ([(s,i+l*t) for t in range(w,0,-1) for s in (0,1)]
            +row+[(s,j+l*t) for t in range(1,w+1) for s in (0,1)])


def test_open(F,paths):
    a=len(paths)
    sums=[]
    vs=[]
    for r,p in enumerate(paths,1):
        assert {p[0][1],p[-1][1]}=={F-r,F-2*a-1+r}
        assert p[0][0]==0 and p[-1][0]==1
        assert all(i!=j for (i,_),(j,_) in zip(p,p[1:]))
        vs.extend(p)
        sums.extend(x+y for (_,x),(_,y) in zip(p,p[1:]))
    assert sorted(vs)==[(s,i) for s in range(2) for i in range(F)]
    assert sorted(sums+[2*F-1-2*j for j in range(a)])==list(range(2*F))
    count["initial cuts"]+=1


def run_strands(F,paths,w,changes):
    # Orient one arm from each selected return as required by the tile.
    D=2*len(paths)+1
    l=D//5
    change=[0]*len(paths)
    for s,k in changes.items():
        assert D==5*l and 0<s<=l//2 and 0<=3*k<=w
        for i in range(5):
            r=s+i*l
            j=min(r,D-r)-1
            row=paths[j]
            # The first new vertex while extending an end is on the other side.
            if row[FIRST[i]-1][1]+D!=F+r:
                paths[j]=[(1-t,x) for t,x in reversed(row)]
            change[j]+=k*(len(TILE[i])//2-3)
    result=[advance(row,D,w) for row in paths]
    for s,k in changes.items():
        for i in range(5):
            r=s+i*l
            j=min(r,D-r)-1
            row=result[j]
            start=FIRST[i]
            if start:row=row[::-1]
            tail=row[-2*w:]
            assert tail[0]==(start,F+r)
            new=[(start^(u%2),F+s+3*t*D+l*z)
                 for t in range(k) for u,z in enumerate(TILE[i])]
            row=row[:-2*w]+new+tail[6*k:]
            result[j]=row[::-1] if start else row
            count["tile strand changes"]+=k
    return result,change

def moves(a,start,mode):
    D=2*a+1
    F,paths=open_paths(a)
    totals=[]
    for j in range(a+1):
        l=D-2*j
        if j:
            r=paths.pop(0)
            paths=[advance(p,l,1) for p in paths]
            F+=l-1
            assert {r[0][1],r[-1][1]}=={F-l,F-2*l}
            assert len(r)//2==4*j-2+2*sum(start[:j])+change[j-1]
        else:
            r=None
        w=start[j]
        if j:
            paths=[advance(p,l,w) for p in paths]
        else:
            paths,change=run_strands(F,paths,w,mode)
        totals.append((F,l,w,r))
        F+=l*w
    assert F==2*a*a+sum((D-2*i)*w for i,w in enumerate(start))
    return F,totals


def skeleton_check(a,changes):
    widths=[18]+[rng.randint(3,12) for j in range(a)]
    W,layout=moves(a,widths,changes)
    used=bytearray(2*W)
    sums=bytearray(2*W)
    for G,l,w,r in layout:
        for i in range(w):
            for side in range(2):
                used[2*(G+l*i)+side]+=1
        for i in range(2*w):
            sums[2*G+l*i]+=1
        if r:
            sums[2*G-l]+=1
            for b,i in r:
                used[2*i+b]+=1
            for (s,x),(t,y) in zip(r,r[1:]):
                assert s!=t
                sums[x+y]+=1
    assert min(used)==max(used)==min(sums)==max(sums)==1
    count["full layouts"]+=1
    count["layout positions"]+=len(used)


def actual(a):
    # The old tree is the star on [0,D]. The selected edges are 0--l_j.
    # Choose small admissible widths by checking the exact block tests.
    D=2*a+1
    P=0
    plans=[]
    for j in range(a,-1,-1):
        l=D-2*j
        assert P%l==0
        x=P//l
        H=max(x+1,8)
        while True:
            if j and (P+l*2*H+l-1)%(l+2):
                H+=1
                continue
            A=(2*H+3*x+2)//3+3
            A+=(A+x+2)%2
            s=plan(x,x+1,H,bool(j),1,A)
            if s:break
            H+=1
        plans.insert(0,(x,s))
        P+=l*2*H+l-1
    widths=[s[-1] for x,s in plans]
    W,layout=moves(a,widths,{})
    N=2*W+D
    label=bytearray(N+1)
    diff=bytearray(N+1)
    label[W:W+D+1]=bytes([1])*(D+1)
    for j in range(2,D+1,2):diff[j]=1
    for (x,s),(G,l,w,r) in zip(plans,layout):
        pair=None
        if r:
            pair=[(t,(i-G)//l) for t,i in (r[0],r[-1])]
        local=layer(x,x+1,s,pair)
        if r and local.index(pair[1])<local.index(pair[0]):
            r=r[::-1]
            pair=pair[::-1]
        seq=[]
        for t,i in local:
            if i>=0:
                z=G+l*i
                seq.append(z if t==0 else N-z)
            elif (t,i)==pair[0]:
                seq.extend(z if b==0 else N-z for b,z in r)
            else:
                assert (t,i)==pair[1]
        assert seq[0]==W and seq[-1]==W+l
        for z in seq[1:-1]:label[z]+=1
        for u,v in zip(seq,seq[1:]):diff[abs(u-v)]+=1
    assert min(label)==max(label)==1 and diff[0]==0 and min(diff[1:])==max(diff)==1
    count["literal trees"]+=1
    count["literal vertices"]+=N+1
    count["most literal layers"]=max(count["most literal layers"],a+1)

def connector(a,b,D,res):
    S=len(a.lab)+len(b.lab)
    for z in [a,b]:
        if z.lab[-1]>=z.cut:z.comp()
    if (len(a.tail())+len(b.tail())+1-res)%2:
        a.append(2*len(a.lab),True)
        a.comp()
    x,y=a.lab[-1],b.lab[-1]
    c,d=a.cut,b.cut
    z=c+d
    a.append(d+x+1)
    a.invert()
    b.append(c+y+1)
    b.invert()
    assert a.lab[-1]==b.lab[-1]==z
    q=z+1
    def length(q):
        return len(a.tail())+len(b.tail())+2*q+1
    while length(q)<2*D or length(q)%4!=res:q+=1
    L=length(q)
    assert L<=100*S+2*D+10
    b.append(q)
    b.invert()
    b.comp()
    assert b.lab[-1]==b.cut+z
    A=[v+b.cut for v in a.lab]
    B=[v+(len(A) if v>=b.cut else 0) for v in b.lab]
    diffs=[abs(labels[i]-labels[j]) for labels,obj in [(A,a),(B,b)]
           for i,j in obj.edges()]+[abs(A[-1]-B[-1])]
    size=len(A)+len(B)
    assert sorted(A+B)==list(range(size))
    assert sorted(diffs)==list(range(1,size))
    assert size==L+1+len(a.core)+len(b.core)
    count["seed connectors"]+=1


def arithmetic(k,R,n):
    D=400*k*R+5
    a=D//2
    ls=list(range(D,0,-2))
    b=[2*D+rng.randrange(4) for _ in range(k)]
    M=n+sum(b)
    starts=[]
    H=[]
    for j in range(a+1):
        starts.append(M)
        H.append(1000*(M+D+10))
        M+=4*H[-1]
    w=[0]*(a+1)
    P=0
    for j in range(a,0,-1):
        w[j]=200*(P+M+D+10)+(2*D-2 if j==a else 0)
        P+=ls[j]*(w[j]+1)-1
    scale=(P+M+1)*1000*D
    L=[scale+rng.randrange((R-1)*scale+1) for _ in b]
    L=[v+(u-v)%4 for u,v in zip(b,L)]
    W=(sum(L)-sum(b)-4*sum(H))//2
    w[a]-=(P+a*(a+1)-W)%(2*D)
    gap=[0]*(a+1)
    for j in range(a,0,-1):
        gap[j-1]=gap[j]+ls[j]*(w[j]+1)-1
    m=w[0]=(W-a*(a+1)-gap[0])//D
    assert 2*a*a+sum(l*v for l,v in zip(ls,w))==W
    assert m>=20*(sum(L)//2-m*D+2)
    assert all(v%2==0 for v in w)
    # Choose the counts, reserve groups in both directions, then fill leftovers.
    cap=[0]
    total=sum(L)
    pref=0
    for z in L:
        pref+=z
        cap.append(D*pref//(2*total))
    assert cap[-1]==a
    left=[y-x for x,y in zip(cap,cap[1:])]
    assert min(left)>190
    owner=[0]+[-1]*a
    p=D//5
    s=0
    groups={}
    for i in range(k-1):
        for u,v in [(i,i+1),(i+1,i)]:
            groups[u,v]=[]
            for _ in range(6):
                s+=1
                assert s<=p//2
                group=[]
                for t in range(5):
                    r=s+p*t
                    j=min(r,D-r)
                    assert owner[j]==-1
                    o=u if t==0 else v
                    owner[j]=o
                    left[o]-=1
                    group.append(j)
                groups[u,v].append(group)
    needed=[i for i,c in enumerate(left) for _ in range(c)]
    for j in range(1,a+1):
        if owner[j]<0:owner[j]=needed.pop()
    assert not needed
    actual=list(b)
    z=0
    for j,l in enumerate(ls):
        h=w[j]//2
        t0=starts[j]
        later=(M-t0-4*H[j])//2
        # Probe both small and large old endpoints in the arithmetic recursions.
        x0=rng.randrange(min(2000,t0-D+1))
        y0=x0+D+rng.randrange(min(1000,t0-x0-D+1))
        H0,_,(u,v)=pilot(x0,y0,t0,D,l,(-gap[j]-later)%l)
        assert H0==H[j]
        x,rx=divmod(gap[j]+later+u,l)
        y,ry=divmod(gap[j]+later+v,l)
        assert rx==ry==0 and 0<=x<y and h>=100*(y+10)
        assert plan(x,y,h,bool(j))
        size=w[j]+(4*j-2+2*z if j else 0)
        actual[owner[j]]+=4*H[j]+2*size
        z+=w[j]
        count["arithmetic layers"]+=1
    assert sum(actual)==sum(L)
    for i in range(k-1):
        # Resolve one prefix after the previous one has been settled.
        delta=L[i]-actual[i]
        assert delta%2==0
        u,v=(i,i+1) if delta>=0 else (i+1,i)
        rem=abs(delta)//2
        for group in groups[u,v]:
            steps=min(rem,m//3)
            for j,c in zip(group,[1,-1,-1,1,0]):
                actual[owner[j]]+=2*c*steps
            rem-=steps
        assert rem==0 and actual[i]==L[i]
    assert actual==L
    count["exact target vectors"]+=1


if __name__=="__main__":
    check_tile()
    test_blocks()
    for res in range(4):
        for i in range(1,8):
            for j in range(1,8):
                connector(seed(i,i%2),seed(j,j%2),405,res)
        connector(merge(seed(3,True),1,seed(2,False),0),seed(2,True),15,res)
    for a in range(1,51):
        test_open(*open_paths(a))
        skeleton_check(a,{})
    for p in range(3,30,2):
        skeleton_check(5*p//2,{s:rng.randint(1,6) for s in range(1,p//2+1)})
    for a in range(1,6):
        actual(a)
    for k,R in [(1,1),(2,2),(3,1),(3,3),(4,2),(5,1),(7,1)]:
        for n in (0,10**24):
            arithmetic(k,R,n)
    print(dict(count))
