def moves(k,q,r,s):
    for z in range(q,q+3):
        for h in range(k):
            if (z==q and h<s) or (z==q+2 and h>=s):continue
            yield q-1,z,r,h
    for w in range(q-1,q+2):
        for t in range(k):
            if (w==q-1 and t<r) or (w==q+1 and t>=r):continue
            yield w,q,t,s

def norm(m):
    w,z,t,h=m
    return m if w<=z else (z,w,h,t)

def high(m):
    w,z,t,h=norm(m)
    return w>=2 and z==w+1 and t>h

def parity(m):
    w,z,_,_=norm(m)
    return 2*(w%2)+(w+z)%2

def cap(m,q,s):
    w,z,t,h=m
    return (w,t)<=(q+1,s) and (z,h)<=(q+1,s)

def mapped(k,q,r,s):
    for j in range(2,r-s+2):yield q-1,q,r,r+1-j
    for j in range(r-s+1,k+1):
        yield (q-1,q,s+j-1,s) if j<=k-s else (q+1,q,s+j-1-k,s)

positions=transitions=high_count=low_witness_count=0
for k in range(2,51):
    for q in range(3,15):
        for r in range(k):
            for s in range(r):
                positions+=1
                M=set(moves(k,q,r,s));H={m for m in M if high(m)}
                A=set(mapped(k,q,r,s))
                assert H==A,(k,q,r,s,H^A)
                assert all(cap(m,q,s) for m in H)
                for m in range(4):
                    if m//2==q%2:
                        d=m%2;w=(q+d,q,s,s)
                    else:
                        d=1-m%2;w=(q-1,q+d,r,r if d==0 else s)
                    assert w in M and not high(w) and parity(w)==m and cap(w,q,s),(k,q,r,s,m,w)
                    low_witness_count+=1
                transitions+=len(M);high_count+=len(H)
print(positions,transitions,high_count,low_witness_count)
