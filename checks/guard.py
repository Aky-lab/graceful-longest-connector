"""Check guard widths, directed join indices and full pair coverage."""
for D in range(3,152,2):
    F=(D*D-1)//4
    b=F+D+1
    W=2*b+D**2*(3*D+1)
    assert 2*W <= 10*D**3
    pairs=set()
    for d in range(D):
        w=D+d+1
        pad=3*D+1-w
        assert pad>D and w>D
        for _ in range(D):
            b+=pad
            i,j=b+w-2-2*d,b+w-1
            assert F<=i<=W-1-F and F<=j<=W-1-F
            assert (i%D,j%D) not in pairs
            pairs.add((i%D,j%D))
            b+=w
    assert len(pairs)==D*D and b+F+D+1==W
print("Guarded paths checked for every odd stride 3 through 151")
