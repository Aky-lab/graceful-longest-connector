"""Checks for polynomial maximum connector, using actual integer labels."""
from array import array
from collections import Counter
from random import Random
from verify_strided_returns import alpha, open_paths, advance
from verify_staggered_row_closure import Staggered
from verify_paired_turns import join, walk, patch

hits=Counter()
rng=Random(58371)


def runorder(e,E):
    assert e%2==0 and E%(e+2)==0
    return [b+i+t for b in range(0,E,e+2) for i in range(e,-1,-2) for t in (0,1)]


def offsets(c,E):
    assert 5<=c<=4*E-3 and c%2
    z=(c-5)//2
    i=min(E-2,2*(z//2))
    t=z-i
    assert 0<=i<=E-2 and i%2==0 and 0<=t<=E-2
    return i,t


def micro():
    # Orient from the side of the remote connections towards the core.
    for e in range(2,18,2):
        for E in (e+2,2*(e+2),3*(e+2)):
            order=runorder(e,E)
            assert order[0]==e and order[-1]==E-e-1
            assert sorted([2*x for x in order]+[x+y for x,y in zip(order,order[1:])])==list(range(2*E-1))
            for c in range(5,4*E-2,2):
                i,j=offsets(c,E)
                q=3
                D=3*q
                adj={}
                left=[]
                right=[]
                before=[]
                for r in (1,4,7):
                    # Mirror the position around DE.
                    tr=[(s,D*(E-1-x)+r) for x in range(E) for s in (0,1)]
                    ac=[(s,D*(E-1-x)+D-r) for x in reversed(order) for s in (0,1)]
                    row=tr+ac
                    left.append(row[0])
                    right.append(row[-1])
                    before.extend(row)
                    for x,y in zip(row,row[1:]):join(adj,x,y)
                patch(adj,q,1,0,E-2-j,E-2-order[i],lambda s,x:(s,x))
                x=walk(adj,left[0],left[2])
                y=walk(adj,right[0],right[2])
                z=walk(adj,left[1],right[1])
                assert len(x)+len(y)==2*c
                assert sorted(x+y+z)==sorted(before)
                hits["local early shares"]+=1


OLD=[40,55,41,54,42,53,43,52,44,51,45,50,46,49,47,48,32,63,33,62,34,61,35,60,36,59,37,58,38,57,39,56,24,71,23,72,22,73,21,74,20,75,19,76,30,65,31,64,28,67,29,66,26,68,27,70,25,69,11,84,10,85,13,82,12,83,15,80,14,81,17,79,16,77,18,78,2,93,1,94,0,95,5,90,4,91,3,92,8,87,9,86,6,89,7,88]


def full(early,extreme):
    d=9
    M=len(OLD)-1
    assert sorted(OLD)==list(range(M+1))
    assert sorted(abs(x-y) for x,y in zip(OLD,OLD[1:]))==list(range(1,M+1))
    F,rows=open_paths(4)
    markpos={0:39,1:47,4:6,7:61,6:81}
    marks={j:sorted(OLD[i:i+2]) for j,i in markpos.items()}
    for j,(x,y) in marks.items():assert x%d==y%d==(F-j)%d
    # The two A,C marks are both decreasing along the old path.
    assert OLD[47]>OLD[48] and OLD[61]>OLD[62]
    X,Y=marks[0]
    K=2
    s=(K+1)*d-1-2*F
    while s<=X:
        K+=2
        s+=2*d
    P=s+F
    data={j:((x+P+j)//d,(y+P+j)//d) for j,(x,y) in marks.items()}
    x,y=data[0]
    x0=x-K
    e=2*(1+max(v for u,v in data.values()))
    slack=[0]*d
    slack[0]=x0
    for j in (1,4,7,6):slack[j]=e
    for t in range(d):
        slack[6]=e+2*t
        if sum(i*v for i,v in enumerate(slack))%d==0:break
    R=Staggered(slack)
    for i in range(d-1,0,-1):R.pay(i,R.a[i])
    if R.origin>=d:R.rotate(d)
    assert not R.origin and R.index==list(range(d)) and R.a==[sum(slack)]+[0]*8
    q=R.order//d
    E=2*(e+2)
    order=runorder(e,E)
    h0=max(slack)*2+1
    h=h0+E+q
    w=h+1+(h%2==0)
    delta=sum(slack)-x
    m=4*w
    H=(m+w)//2
    A=4*H//5
    A+=(A+y+1)%2
    B=H+x+delta//2+1
    C=(A+2*H+y+1)//2
    W=s+2*F+d*(w+m-1)+1
    N=2*W+M
    assert m+w-C-h>sum(slack)
    def rank(side,t):
        return W-1-t if not side else W+M+1+t
    def rank2(side,v):
        return rank(side,W-1-v)
    def conv(start,r,p):
        return [rank(side,P+start+r+d*j) for side,j in p]
    pieces=[[] for _ in range(d)]
    xpaths={}
    sides=[int(j in marks) for j in range(d)]
    for j in (1,4,7,6):
        u,v=data[j]
        z=slack[j]//2-v
        assert z>0
        length=2*z+v
        left=alpha(0,z,1,0)+alpha(z,z+v,0,v-u-1)
        assert left[-1]==(1,2*z+u)
        xpaths[j]=conv(0,j,left)[::-1]
        pieces[j]=conv(0,j,alpha(length,h0-length,1,length+v))
        pieces[d-j]=conv(0,d-j,alpha(0,h0,0,0))
    pieces[0]=conv(0,0,alpha(0,h0,1,x0))
    for j in range(d):
        if j in (1,4,7):
            block=[(s,t) for t in order for s in (1,0)]
        elif not sides[j]:
            block=[(s,t) for t in range(E) for s in (0,1)]
        else:
            block=alpha(0,E,1,slack[j])
        pieces[j].extend(conv(d*h0,j,block))
    starts=list(range(d))
    end=(h0+E)*d
    for step in R.plan:
        p,u,L,entry=step[:4]
        for i,r in enumerate(starts):
            j=p[r]
            off=0
            if len(step)>4:
                first,old=step[4:]
                pieces[i].extend(conv(end,r,alpha(0,first[r],sides[i],old[r])))
                off=first[j]
            pieces[i].extend(conv(end,j,alpha(off,L+(j<u)-off,sides[i],entry[r])))
            starts[i]=(j-u)%d
        end+=L*d+u
    assert end==h*d and starts==list(range(d))
    for i in range(d):
        size=w-h-1 if i else w+m-h-C
        if size:
            pieces[i].extend(conv(end,i,alpha(0,size,sides[i],R.a[i])))
    def outer(l,w,e):
        return [rank2(side,F+d*t) for side,t in alpha(l,w,1,e)]
    central=[rank(side,t) for side,t in alpha(0,s,1,X)]
    central+=pieces[0]+outer(0,A,2*A-1-C-delta-x)
    central+=outer(B,C-B,B-1-(C+x+delta-A))
    central+=outer(A,B-A,2*C-1-w-m-y-A)[::-1]
    central=[W+X]+central+[W+Y]
    paths=[central]
    def orient(row,r):
        return row if row[0][1]==F-d+r else [(1-side,x) for side,x in reversed(row)]
    for j in (1,4,7,6):
        l,r=marks[j]
        row=orient(rows[min(j,d-j)-1],j)
        low=[rank(side,s+x) for side,x in row]
        ret=[rank2(side,x) for side,x in advance(row,d,m)]
        paths.append([W+l]+xpaths[j]+low+pieces[d-j]+ret+pieces[j][::-1]+[W+r])
        assert (len(paths[-1])-2)%4==0
    assert (len(central)-2)%4==0
    # Degree-two adjacency on actual label values, including every old edge.
    edges=array('i',[-1])*(2*(N+1))
    def add(a,b):
        for v,u in ((a,b),(b,a)):
            j=2*v+(edges[2*v]!=-1)
            assert edges[j]==-1
            edges[j]=u
    def drop(a,b):
        for v,u in ((a,b),(b,a)):
            j=2*v+(edges[2*v]!=u)
            assert edges[j]==u
            edges[j]=-1
    for p in paths:
        for i,j in zip(p,p[1:]):add(i,j)
    for i,(l,r) in enumerate(zip(OLD,OLD[1:])):
        if i not in markpos.values():add(l+W,r+W)
    width=E if early else m
    c=(5,4*width-3,2*width+1)[extreme]
    if early:
        i,j=offsets(c,E)
        t,u=E-2-j,E-2-order[i]
        def rv(side,r):return rank(side,P+d*(h0+E)-r)
    else:
        i,j=offsets(c,m)
        t,u=m-2-i,m-2-j
        def rv(side,r):return rank2(side,F+r)
    for r,side,beg in [(1,0,t),(2,1,u)]:
        def edge(i,j):
            base=r+9*beg
            return rv(side,base+3*i),rv(side^1,base+3*j)
        for i,j in [(0,3),(1,4),(2,2)]:drop(*edge(i,j))
        for i,j in [(0,4),(1,2),(2,3)]:add(*edge(i,j))
    start=OLD[0]+W
    stop=OLD[-1]+W
    prev,cur=-1,start
    seen=bytearray(N+1)
    lengths=bytearray(N+1)
    positions={}
    for step in range(N+1):
        assert cur>=0 and not seen[cur]
        seen[cur]=1
        if W<=cur<=M+W:positions[cur-W]=step
        if cur==stop:
            assert step==N
            break
        a,b=edges[2*cur],edges[2*cur+1]
        assert prev in (a,b)
        nxt=b if prev==a else a
        length=abs(cur-nxt)
        assert length and not lengths[length]
        lengths[length]=1
        prev,cur=cur,nxt
    assert cur==stop and sum(seen)==N+1 and sum(lengths)==N
    P0=4*h0+2*(1+2)
    if not early:
        P0+=4*E+sum(R.taken[j]+w-h-1 for j in (1,8,7,2))
    assert positions[OLD[62]]-positions[OLD[47]]==15+2*(P0+c)
    hits["early trees" if early else "late trees"]+=1
    hits["vertices"]+=N+1


def allocation(L,D,cut):
    # Test the allocation independently of the seed theorem. All lengths are
    # edge counts. The arrays fixed, total count twice the numbers of units.
    k=len(L)
    assert D%6==3 and D>100*k and max(L)==L[0]
    q=D//3
    T=sum(L)
    theta=[D*t for t in L]  # weights in units of 1/T
    heavy=[i for i in range(k) if theta[i]>=20*T]
    light=[i for i in range(k) if theta[i]<20*T]
    assert heavy[0]==0
    parent={v:u for u,v in zip(heavy,heavy[1:])}
    cap=[theta[i]//(12*T) for i in heavy]
    for v in light:
        j=next(j for j in range(len(cap)) if cap[j])
        cap[j]-=1
        parent[v]=heavy[j]
    degree=Counter(parent.keys())+Counter(parent.values())
    order=(heavy+light)[1:][::-1]
    z=theta[:]
    whole=[0]*k
    beta=[0]*k
    triple={}
    for s,i in enumerate(order,2):
        whole[i]=max(0,(z[i]-T)//(2*T))
        beta[i]=z[i]-2*whole[i]*T
        assert 0<beta[i]<3*T
        if beta[i]<T:assert i in light and not whole[i]
        z[parent[i]]-=6*T-beta[i]
        triple[i]=[min(r,D-r) for r in (s,s+q,s+2*q)]
    whole[0],rem=divmod(z[0]-T,2*T)
    assert not rem and whole[0]>=0
    assert 1+2*sum(whole)+6*(k-1)==D
    used={j for rows in triple.values() for j in rows}
    assert len(used)==3*(k-1) and 1 not in used
    spare=[j for j in range(1,D//2+1) if j not in used]
    b=[10*D**3+(l-2*degree[i]-10*D**3)%4 for i,l in enumerate(L)]
    b[0]+=4*(k+1)**2*cut
    b[0]+=(T-sum(b))%(4*D)
    W=(T-sum(b))//2
    assert W%(2*D)==0
    assert all((L[i]-b[i])%4==2*(degree[i]%2) for i in range(k))
    K=2*(cut//10000)
    e=4*K+2
    h0=2*(e+2*D)+1
    route=D*cut
    w0=h0+route+1
    w0+=w0%2
    rho=2*(w0-h0-1)
    R0=D**5*cut
    E=R0+(-R0)%(e+2)
    for it in range(k+1):
        if all(abs(t-8*E)>20*R0 for t in L):break
        E+=6*R0+(-6*R0)%(e+2)
    else:raise AssertionError
    hits["skipped widths"]+=it
    assert E%(e+2)==0 and R0<=E<=100*D*R0
    w=E+w0
    m=W//D-K-w
    G=T-2*D*m
    assert m%2==0 and m>10*G and G-2*D*E<2*R0
    # Vary row counts while keeping their sum, parity and positivity.
    post=[rho]*(D//2+1)
    for j in range(1,D//2,2):
        a=2*rng.randrange(route//2)
        post[j]+=a
        post[j+1]-=a
    fixed=b[:]
    F=(D//2)*(D//2+1)
    fixed[0]+=2*((K+1)*D-1-2*F+w)
    for i in range(k):
        for _ in range(whole[i]):
            j=spare.pop()
            fixed[i]+=2*(2*h0+2*E+post[j]+4*j)
    prefix={}
    for i in order:
        A,B,C=triple[i]
        prefix[i]=4*h0+2*(A+C)
        fixed[i]+=2*(prefix[i]+4*E+post[A]+post[C])
        fixed[parent[i]]+=2*(2*h0+2*E+post[B]+2*B+2*(A+B+C))
    assert not spare and sum(fixed)==G
    assert all((v-u)%4==0 for u,v in zip(b,fixed))
    corr=[(l-g)*T-2*m*t for l,g,t in zip(L,fixed,theta)]
    total=[f+4*m*n for f,n in zip(fixed,whole)]
    total[0]+=2*m
    for i in order:
        assert abs(corr[i])<=G*T
        x,rem=divmod(2*beta[i]*m+corr[i],2*T)
        assert not rem and x%2
        corr[parent[i]]+=corr[i]
        A,B,C=triple[i]
        if beta[i]<T and L[i]<8*E:
            assert degree[i]==1 and x<0
            c=(L[i]-b[i])//2-prefix[i]
            offsets(c,E)
            refund=4*E+post[A]+post[C]
            assert x==c-refund
            total[i]+=2*(c-refund)
            total[parent[i]]+=2*(6*m+refund-c)
            hits["early transfers"]+=1
        else:
            offsets(x,m)
            total[i]+=2*x
            total[parent[i]]+=2*(6*m-x)
            hits["late transfers"]+=1
            if beta[i]<T:hits["light late"]+=1
    assert total==L and corr[0]==0
    hits["allocations"]+=1


def large():
    for k in (1,2,5,12,43,99):
        D=102*k+3
        cut=D**4*31
        R0=D**5*cut
        largest=D**10*cut
        for L in ([largest+i for i in range(k)],
                  [largest]+[cut+j for j in range(1,k)],
                  [largest]+[8*R0*(1+6*j)+j for j in range(k-1)],
                  [largest]+[largest//D+j for j in range(1,k)],
                  [cut*(1<<(40*(k-i)+500))+i for i in range(k)]):
            allocation(sorted(L,reverse=True),D,cut)
        for _ in range(10):
            L=[largest]+[rng.choice([cut,11*R0,largest//(2*D),largest//4])+rng.randrange(cut)
                         for _ in range(k-1)]
            allocation(L,D,cut)


if __name__=="__main__":
    micro()
    large()
    for early in (False,True):
        for extreme in range(3):full(early,extreme)
    print(hits)
