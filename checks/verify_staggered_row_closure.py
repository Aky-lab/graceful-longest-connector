"""Direct and symbolic replays for staggered row closure."""
from collections import Counter
from random import Random
from verify_parallel_row_closure import Router, perm_word, full, hits

rng=Random(708132)
checks=Counter()


class Staggered(Router):
    def bulk(self,t):
        d=self.d
        value=1+t*d
        assert t>0 and t%2==0 and self.a[-1]>=value
        old=self.a
        first=[max(old)+1+t*i for i in range(d)]
        p=[(i+2)%d for i in range(d)]
        out=[]
        for i,j in enumerate(p):
            g=(i+1)%d
            e=old[i]+(2*g-i-j)//d+2*first[g]-first[i]-first[j]
            out.append(e)
            # Local coordinates are relative to the beginning of the step.
            last=i-d+d*(first[i]-old[i])
            arrive=j+d*(first[j]+e)
            assert last+arrive==2*g-d+2*d*first[g]
        assert out==old[:-2]+[old[-2]+value,old[-1]-value]
        L=max(first)+max(out)+1
        self.plan.append((p,2,L,out,first,old))
        self.order+=L*d+2
        self.origin=(self.origin+2)%(2*d)
        self.a=out
        for i,r in enumerate(self.index):
            j=p[r]
            self.taken[i]+=first[r]+L+(j<2)-first[j]
        checks["bulk transfers"]+=1

    def pay(self,r,n):
        if not n:return
        d=self.d
        self.rotate((r+1)%d)
        count=1+(n-1)%(2*d)
        t=(n-count)//d
        if t:
            self.bulk(t)
            count-=1
        for _ in range(count):
            self.go([(i+2)%d for i in range(d)],2)
        self.rotate(d-1-r)


def compare():
    for d in (3,5,7,9,15,21):
        for _ in range(50):
            a=[rng.randrange(80) for _ in range(d)]
            j=rng.randrange(d)
            n=rng.randrange(200)+1
            a[j]+=n
            old,new=Router(a),Staggered(a)
            for s in (old,new):s.pay(j,n)
            assert old.a==new.a and old.index==new.index and old.origin==new.origin
            assert len(new.plan)<=2*d+2
            assert all((u-v-old.order//d+new.order//d)%2==0 for u,v in zip(old.taken,new.taken))
            checks["comparisons"]+=1


def big():
    for d in (15,105):
        for scale in (10**12,10**120):
            a=[rng.randint(scale,2*scale) for _ in range(d)]
            p=list(range(d))
            rng.shuffle(p)
            word=perm_word(p)
            r=Staggered(a)
            r.route(word,p,True)
            u=(-r.origin*pow(2,-1,d))%d
            a[1]+=(-u)%d
            a[2]+=u
            r=Staggered(a)
            r.route(word,p,True)
            assert r.origin==0 and r.a==[sum(a)]+[0]*(d-1)
            assert len(r.plan)<3*d*(2*d+2)+len(word)+2
            assert r.order<100*d**3*(sum(a)+1)
            checks["large routings"]+=1


if __name__=="__main__":
    compare()
    for d in (3,5,7,9):
        full(d,list(range(d)),[],18,router=Staggered)
    full(7,[(i*2)%7 for i in range(7)],[[(i*2)%7 for i in range(7)]],10,router=Staggered)
    big()
    print(checks,hits)
