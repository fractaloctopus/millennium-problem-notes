#include <bits/stdc++.h>
using namespace std;
using I=long long;using R=long double;
struct Sum{R s=0,c=0;void add(R a){R t=a-c,b=s+t;c=(b-s)-t;s=b;}};
struct State{R t,v,b;};
struct Event{I n,id,slot;bool operator<(const Event&x)const{return n<x.n;}};
struct Row{I p,x,y; R F,l,r;State z[7];};
int main(){
 ifstream f("scan.csv");string line;getline(f,line);
 vector<Row> rows;vector<Event> ev;
 while(getline(f,line)){replace(line.begin(),line.end(),',',' ');istringstream s(line);Row a{};R edge,need,fut;s>>a.p>>a.l>>a.r>>edge>>need>>fut>>a.F;
 I p=a.p;a.x=(5*p+3)/4;a.y=(3*p+1)/2;
 int k=0;for(I n:{p,a.x-1,a.y-1,2*p,2*p+1,2*a.x-2,2*a.y-2})ev.push_back({n,(I)rows.size(),k++});rows.push_back(a);}
 assert(rows.size()==132774);sort(ev.begin(),ev.end());
 vector<I> primes;I end=ev.back().n;
 for(I j=3;j*j<=end;j+=2){bool ok=true;for(I d:primes){if(d*d>j)break;if(j%d==0){ok=false;break;}}if(ok)primes.push_back(j);}
 Sum T,V,B;T.add(logl(2));V.add(logl(2)/2); B.add(logl(2));
 size_t idx=0;const I size=262144;vector<char> sieve(size);
 for(I l=1;l<=end/2;l+=size){
  I h=min(l+size,end/2+1);fill(sieve.begin(),sieve.end(),1);
  for(I d:primes){if(d*d>2*h-1)break;
   for(I j=max(d*d/2,l+((d-1)/2-l%d+d)%d);j<h;j+=d)sieve[j-l]=0;}
  for(I j=l;j<h;j++){
   if(sieve[j-l]){R a=logl(2*j+1);T.add(a);V.add(a/(2*j+1));B.add(a/(j+1));}
   while(idx<ev.size()&&(ev[idx].n-1)/2==j){auto e=ev[idx++];rows[e.id].z[e.slot]={T.s,V.s,B.s};}
  }
 }
 assert(idx==ev.size());
 cout<<"p,shortPast,widePast,shortLater,wideLater,F\n"<<setprecision(16);
 for(auto &a:rows){
  auto [p,x,y,F,left,right,z]=a;
  R rt=sqrtl(p),K=rt*(1.L/(2*(p+1))-1.L/(3*x)-1.L/(6*y));
  auto H=[&](I b,int k){return (z[k].v-z[0].v-(z[k].t-z[0].t)/b)/2;};
  auto harmonic=[](I n){if(n<1000){R s=0;for(I j=1;j<=n;j++)s+=1.L/j;return s;}R t=1.L/n;return logl(n)+0.57721566490153286060651209L+t/2-t*t/12+powl(t,4)/120;};
  auto J=[&](I b){return (harmonic(b)-harmonic(p+1)-p*(1.L/(p+1)-1.L/b))/2;};
  R rate=z[3].t-2*z[0].t+p*(z[4].t-z[3].t)/(2*p+1)-.5L-1/(8.L*p*(p+1)*(2*p+1));
  assert(fabsl(rate-right)<1e-7L);right=rate;
  R credit=-K*right;
  R past=K*(z[4].t-z[3].t+right)+rt*(2*(J(x)-H(x,1))+J(y)-H(y,2))*2/3;
  auto P=[&](I b,int k){return (z[k].b-z[4].b-(z[k].t-z[4].t)/b)/2-2*J(b);};
  R future=rt*(2*P(x,5)+P(y,6))/3;
  assert(fabsl(past+credit+future-F)<1e-8L);
  auto retained=[&](I b,int k){return rt*((z[4].t-z[3].t)*(1.L/(p+1)-1.L/b)/2+2*(J(b)-H(b,k)));};
  R h1=retained(x,1),h2=retained(y,2);
  assert(fabsl((2*h1+h2)/3-past-credit)<1e-8L);
  cout<<p<<','<<h1<<','<<h2<<','<<rt*P(x,5)<<','<<rt*P(y,6)<<','<<past+credit+future<<'\n';
 }
}
