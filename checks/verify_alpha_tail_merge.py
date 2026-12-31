"""Check the two-tail merge on actual alpha orders, including every tail edge."""
from dataclasses import dataclass
from collections import Counter
from itertools import product

hits = Counter()


def indices(b, odd, e):
    """Class-index order, following the local ExactPath/PathOrders.lean."""
    assert 0 <= e < b+odd and not (odd and b and 2*e == b)
    if e == 0:
        return [i//2 for i in range(2*b+odd)]
    if 2*e > b-1+odd:
        other = indices(b,odd,b-1+odd-e)
        return [b-1+(odd if i%2==0 else 0)-x for i,x in enumerate(other)]
    if not odd and 2*e+1==b:
        return ([e-(i+1)//2 for i in range(2*e+1)] +
                [2*e-i//2 for i in range(2*e+1)])
    out = []
    offset = 0
    while (2*e < b if odd else 2*e+1 < b):
        p = e+1+int(odd and b==3*e+1)
        if p==e+1:
            block = [e-i//2 for i in range(2*p)]
        else:
            block = indices(p,False,e)
        out.extend(offset+x for x in block)
        offset += p
        b -= p
    out.extend(offset+x for x in indices(b,odd,e))
    return out


def alpha(b, odd, e):
    f = indices(b,odd,e)
    path = [b+x if i%2==0 else b-1-x for i,x in enumerate(f)]
    assert path[0]==b+e and path[-1]==(2*b-e if odd else e)
    assert sorted(path)==list(range(len(path)))
    assert sorted(abs(a-c) for a,c in zip(path,path[1:]))==list(range(1,len(path)))
    return path


@dataclass
class Seed:
    # Vertices of the core come first, then the path in order from its base.
    core: list
    base: int
    cut: int
    lab: list

    def tail(self):
        return list(range(len(self.core)+1,len(self.lab)))

    def edges(self):
        t = [self.base]+self.tail()
        return self.core + list(zip(t,t[1:]))

    def check(self):
        n = len(self.lab)
        assert self.tail()
        assert sorted(self.lab)==list(range(n))
        assert all((self.lab[i]<self.cut)!=(self.lab[j]<self.cut) for i,j in self.edges())
        assert sorted(abs(self.lab[i]-self.lab[j]) for i,j in self.edges())==list(range(1,n))

    def comp(self):
        n = len(self.lab)
        self.lab = [n-1-i for i in self.lab]
        self.cut = n-self.cut

    def invert(self):
        self.lab = [self.cut-1-z+(len(self.lab) if z>=self.cut else 0) for z in self.lab]

    def append(self,v,odd=False):
        y = self.lab[-1]
        assert y<self.cut
        path = alpha(v,odd,y)
        n = len(self.lab)
        self.lab = [z+v for z in self.lab]+[z+(n if z>=v else 0) for z in path]
        self.cut += v
        self.check()

    def prepare(self,u,low):
        if self.lab[-1]>=self.cut:
            self.comp()
        if (self.lab[u]<self.cut)!=low:
            self.append(2*len(self.lab),True)
            self.comp()
            hits["parity"] += 1
        assert self.lab[-1]<self.cut and (self.lab[u]<self.cut)==low

    def inverted_extension(self,v):
        self.invert()
        self.append(v)
        self.invert()
        self.check()


def merge(A,u,B,w,extra=0,common_pad=0):
    initial = len(A.lab)+len(B.lab)
    A.prepare(u,True)
    B.prepare(w,False)
    B.inverted_extension(len(B.lab)+2*len(A.lab)+extra)
    a,b = len(A.lab),len(B.lab)
    z = B.lab[w]-B.cut
    A.append(z-A.lab[u])
    A.inverted_extension(len(A.lab)+3*b+common_pad)
    a = len(A.lab)
    d = abs(B.lab[B.base]-B.lab[B.tail()[0]])
    t = B.lab[-1]
    y = A.lab[-1]
    p = d+t-(b-B.cut)+y
    assert p>2*t
    path = alpha(p, True,t)
    # First insert B, then A. Reorder vertices by their final core and tail.
    L = [v+p+B.cut for v in A.lab]
    R = [v+p+(a if v>=B.cut else 0) for v in B.lab]
    P = [v+(a+b if v>=p else 0) for v in path]
    assert abs(L[u]-R[w])==a and abs(P[0]-R[-1])==b+a
    assert P[-1]-L[-1]==d+a==abs(R[B.base]-R[B.tail()[0]])
    i,j = len(A.core)+1,len(B.core)+1
    core = A.core+[(u,i+w)]+[(s+i,t+i) for s,t in B.core]
    lab = L[:i]+R[:j]+L[i:]+P[::-1]+R[j:][::-1]
    res = Seed(core,A.base,A.cut+B.cut+p,lab)
    res.check()
    assert len(lab)<=2048*(initial+extra+common_pad)
    hits["merged"] += 1
    hits["largest"] = max(hits["largest"],len(lab))
    return res


def seed(n,star):
    if star:
        res = Seed([(0,i) for i in range(1,n)],0,1,list(range(n+1)))
    else:
        res = Seed([(i,i+1) for i in range(n-1)],n-1,(n+2)//2,
                   [i//2 if i%2==0 else n-i//2 for i in range(n+1)])
    res.check()
    return res


def run():
    for b in range(1,90):
        for odd in [False,True]:
            for e in range(b+odd):
                if not odd or b!=2*e:
                    alpha(b,odd,e)
                    hits["paths"] += 1
    for n,m,sa,sb in product(range(1,5),range(1,5),range(2),range(2)):
        for u,w in product(range(n),range(m)):
            merge(seed(n,sa),u,seed(m,sb),w)
    for i in range(3):
        F = merge(seed(3,False),i,seed(2,True),0)
        B = merge(seed(2,False),0,seed(3,True),i)
        merge(F,i,B,i+2)
    print(dict(hits))


if __name__=='__main__':
    run()
