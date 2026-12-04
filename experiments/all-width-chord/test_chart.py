def chart(k,q,x,y):
    a,b=sorted((x%(k+2),y%(k+2)))
    g,n=b-a,k+2-b
    if k<=3:return 1 if a==0 else 2 if k==3 and a==1 and g==2 else 0
    if q==2 and a==1 and b==4:return 3
    if a==0:return 0
    if g==2 and a<=2:return a+1
    return n

def original(k,q,r,s):
    L=k+2;raw=q-s-3;h=r-s+1;z=raw%L
    p,g=(z,L-h) if z<h else (z-h,h)
    n=L-p-g
    if k<=3:return 1 if p==0 else 2 if k==3 and p==1 and g==2 else 0
    if q==2 and r==3 and s==1:return 3
    if p==0:return 0
    if g==2 and p<=2:return p+1
    return n # n<=4 and g<=4 imply both base and positive offset equal n

N=M=S=0
for k in range(2,5):
    for q in range(-100,101):
        for r in range(1,k):
            for s in range(r):
                assert original(k,q,r,s)==chart(k,q,q-s-3,q-r-4)
                N+=1
                if q>=3:
                    for t in range(s):
                        assert chart(k,q,q-t-3,q-s-4)==chart(k,q-1,q-t-3,q-s-4)
                        S+=1
    for q in range(3,101):
        for t in range(k+2):
            for h in range(2,k+1):
                v=chart(k,q,t,t-h)
                U={chart(k,q-1,t-h-1,t-h-1+j) for j in range(2,h+1)}|{chart(k,q-1,t-1,t-1-j) for j in range(h,k+1)}
                assert v not in U and set(range(v))<=U,(k,q,t,h,v,U)
                M+=1
print(f'formula={N}, chord_mex={M}, same_layer={S}')
