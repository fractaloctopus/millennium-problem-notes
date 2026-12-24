from pathlib import Path
import csv
src=Path('../018/check_events.py').read_text().split('for start,end,cap')[0]
exec(src.replace('10002','100002').replace('10001','100001'))
with open('exceptions.csv','w') as f, open('paths.csv','w') as g:
 out=csv.writer(f); trace=csv.writer(g)
 out.writerow('start first_prime first_reversal length prime_number_in_window old_at_prime reset_at_prime old_at_reversal reset_at_reversal'.split())
 trace.writerow('start end prime retained reset'.split())
 for a,fp,first,last,num,segments in (map(int,r) for r in list(csv.reader(open('starts.csv')))[1:]):
    if first==fp:continue
    v=R[a-1:a+257]
    h=[v[0]]
    total=b=D(0)
    ps=[];found=[];intervals=0
    for j in range(1,len(v)):
        total+=v[j-1];h.append(total/j)
        if j==1:continue
        n=a+j-2
        if pr[n]:ps.append(n)
        b+=contrast(v,h,j-1)/(n+1)
        old=A[n]-A[a-1]
        trace.writerow([a,n,pr[n],old,b])
        assert min(abs(b),abs(old))>D('1e-46')
        if n==fp:at=(old,b)
        if b>0 and old<0:
            if not found or found[-1]!=n-1:intervals+=1
            if not found:
                out.writerow([a,fp,n,n-a+1,len(ps),*at,old,b])
                print(a,fp,n,len(ps),*[f'{v:.4g}' for v in (*at,old,b)])
            found.append(n)
    assert (ps[0],found[0],found[-1],len(found),intervals)==(fp,first,last,num,segments)
