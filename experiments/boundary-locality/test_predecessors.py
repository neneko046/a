# Invert legal moves into the corrected strip, excluding strip sources.
N=E=0
for k in range(2,101):
    for c in (0,1):
        if c==1 and k<4: continue
        H=3*k+c
        actual=set()
        for h in range(c+1):
            for t in range(h+1,k):
                for x,y in [(2*k+t,3*k+h),(3*k+h,2*k+t)]:
                    predecessors=(
                        [(x+k,b) for b in range(max(0,y-k+1),min(H,y+k)+1) if x+k<=H]
                        +[(a,y+k) for a in range(max(0,x-k+1),min(H,x+k)+1) if y+k<=H])
                    for a,b in predecessors:
                        a,b=sorted((a,b))
                        if a//k==2 and b//k==3 and b%k<a%k: continue
                        actual.add((a,b,min(x,y),max(x,y)))
        expected={(a,b,2*k+1,3*k) for a,b in [(2*k+1,3*k+1),(3*k,3*k+1),(3*k+1,3*k+1)]} if c else set()
        assert actual==expected,(k,c,actual,expected)
        N+=1
        E+=len(actual)
assert (N,E)==(196,291)
print(N,E)
