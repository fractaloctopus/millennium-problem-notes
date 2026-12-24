// Study 040, 2026-12-23 UTC. Only the peak indices are inputs.
#include <bits/stdc++.h>
using namespace std;
using I=long long; using R=long double;
struct Sum{R v=0,c=0;void add(R x){R y=x-c,t=v+y;c=(t-v)-y;v=t;}};
struct Snap{R u,v,raw,wu,wv,w,iw;};
struct Record{I p,x,y;Snap start;R first;};
int main(){
 const I size=262144;
 vector<Record> records;I p;
 while(cin>>p){assert(13<=p&&p<=4000000000LL);records.push_back({p,(5*p+3)/4,(3*p+1)/2,{},0});}
 I top=records.back().y;
 vector<I> primes;
 for(I j=2;j<=110000;j++){bool ok=true;for(I a:primes){if(a*a>j)break;if(j%a==0){ok=false;break;}}if(ok)primes.push_back(j);}
 vector<char> f(size),g(size);Sum u,v,raw,wu,wv,w,iw;size_t i=0,k=0;
 cout<<setprecision(18)<<"p,first,raw,aligned,U,V,A,D,weighted,corrected,bound\n";
 for(I l=2;l<top;l+=size){
  I h=min(l+size,top);fill(f.begin(),f.end(),1);fill(g.begin(),g.end(),1);
  for(I q:primes){
   if(q*q>2*h)break;
   for(I j=max(q*q,((l+q-1)/q)*q);j<h;j+=q)f[j-l]=0;
   if(q!=2)for(I j=max((q*q+1)/2,l+((q+1)/2-l%q+q)%q);j<h;j+=q)g[j-l]=0;
  }
  for(I j=l;j<h;j++){
   R delta=(g[j-l]?logl(2*j-1):0)-(f[j-l]?2*logl(j):0);
   if(delta>0)u.add(delta);else if(delta<0)v.add(-delta);
   if(i<records.size()&&j==records[i].x){
    records[i].start={u.v,v.v,raw.v,wu.v,wv.v,w.v,iw.v};records[i++].first=delta;
   }
   R wt=1.L/(j*(j+1.L));raw.add(u.v-v.v);wu.add(wt*u.v);wv.add(wt*v.v);w.add(wt);iw.add(wt*j);
   if(k<records.size()&&j==records[k].y-1){
    auto r=records[k++];auto s=r.start;R n=r.y-r.x,U=u.v-s.u,V=v.v-s.v,m=min(U,V);
    R avg=(raw.v-s.raw)/n-(s.u-s.v)-(U-V)/2;
    R sw=1.L/r.x-1.L/r.y,mid=(iw.v-s.iw-r.x*sw)/(n-1),scale=sqrtl(r.p)/6;
    R A=scale*(wu.v-s.wu-s.u*sw-U*mid),D=scale*(wv.v-s.wv-s.v*sw-V*mid);
    R alpha=U?m/U:0,beta=V?m/V:0;
    R cap=(1-alpha)*abs(A)+(1-beta)*abs(D);
    cout<<r.p<<','<<r.first<<','<<avg+r.first/2<<','<<avg<<','<<U<<','<<V<<','<<A<<','<<D<<','<<A-D<<','<<alpha*A-beta*D<<','<<cap<<'\n';
   }
  }
 }
 assert(k==records.size()&&i==k);
}
