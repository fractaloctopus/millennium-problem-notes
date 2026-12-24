// Study 045, 2026-12-24 UTC. Two segmented sieves, j and 2j-1.
#include <bits/stdc++.h>
using namespace std;
using I=long long;using R=long double;
struct Sum{R s=0,c=0;void add(R a){R t=a-c,b=s+t;c=(b-s)-t;s=b;}};
struct A{R o,t,v,u;};
struct Row{I p,x,y;R l,r,w;A pre,mid;};
R harmonic(I n){if(n<1000){R a=0;for(I j=1;j<=n;j++)a+=1.L/j;return a;}
 R b=1.L/n;return logl(n)+0.57721566490153286060651209L+b/2-b*b/12+b*b*b*b/120;}
int main(){
 constexpr I N=8000000000LL,B=262144,end=3*N/2;
 vector<I> primes;
 for(I d=2;d*d<=2*end;d++){bool ok=true;for(I q:primes){if(q*q>d)break;if(d%q==0){ok=false;break;}}if(ok)primes.push_back(d);}
 vector<char> f(B),g(B);vector<Row> a;size_t j1=0,j2=0;
 Sum O,T,V,U;O.add(logl(2));R left=-1;
 cout<<"p,left,right,edge,required,future,F,firstWindow,secondWindow\n"<<setprecision(18);
 for(I L=2;L<=end;L+=B){
  I H=min(end+1,L+B);fill(f.begin(),f.end(),1);fill(g.begin(),g.end(),1);
  for(I q:primes){
   if(q*q>2*H)break;
   for(I j=max(q*q,((L+q-1)/q)*q);j<H;j+=q)f[j-L]=0;
   if(q==2)continue;
   for(I j=max((q*q+1)/2,L+((q+1)/2-L%q+q)%q);j<H;j+=q)g[j-L]=0;
  }
  for(I j=L;j<H;j++){
   R w=g[j-L]?logl(2*j-1):0;
   if(j<=N+1){
    I p=j-1;R r=O.s-2*T.s+(w?p*w/(2*p+1):0)-.5L-1/(8.L*p*(p+1)*(2*p+1));
    if(p>=13&&left>=0&&r<=0)
     a.push_back({p,(5*p+3)/4,(3*p+1)/2,left,r,w,{O.s,T.s,V.s,U.s},{}});
    left=r;
   }
   if(w){O.add(w);V.add(w/j);}
   if(f[j-L]){R t=logl(j);T.add(t);U.add(t/j);}
   if(j1<a.size()&&a[j1].x-1==j)a[j1++].mid={O.s,T.s,V.s,U.s};
   if(j2<a.size()&&a[j2].y-1==j){
    auto [p,x,y,l,r,e,s,m]=a[j2++];
    R rt=sqrtl(p);
    auto W=[&](I b,A z){
     R K=(1.L/(p+1)-1.L/b)/2;
     R J=(harmonic(b)-harmonic(p+1))/2-p*K;
     R post=((z.v-s.v)-(z.o-s.o)/b)/2-e*K-2*J;
     R prior=e*K+2*J-((z.u-s.u)-(z.t-s.t)/b);
     return pair<R,R>{rt*prior,rt*post};};
    auto [h,u]=W(x,m);auto [k,v]=W(y,{O.s,T.s,V.s,U.s});
    R d=.0233L-(2*h+k)/3,t=(2*u+v)/3;
    cout<<p<<','<<l<<','<<r<<','<<e<<','<<d<<','<<t<<','<<.0233L+t-d<<','<<u<<','<<v<<'\n';
   }
  }
 }
 cerr<<j2<<" emitted, "<<a.size()<<" peaks\n";assert(j2==a.size());
}
