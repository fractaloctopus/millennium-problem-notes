// Study 039 | 2026-12-23 UTC | signed jump prefix sums
#include <bits/stdc++.h>
using namespace std;
using R=long double;using I=long long;
struct S{R u=0,v=0,a=0,b=0;R d()const{return u-v;}R r()const{return a-b;}
 S operator-(const S&s)const{return {u-s.u,v-s.v,a-s.a,b-s.b};}};
void add(R&s,R&c,R x){R y=x-c,t=s+y;c=(t-s)-y;s=t;}
struct Case{I p,x,y;R left,right;S start,join,first;};
int main(){
 constexpr I N=4000000000LL,top=3*N/2,B=262144;
 vector<I> primes;
 for(I i=2;i<=110000;i++){bool ok=true;for(I a:primes){if(a*a>i)break;if(i%a==0){ok=false;break;}}if(ok)primes.push_back(i);}
 vector<char> f(B),g(B);
 vector<Case> cases;size_t m1=0,m2=0,m3=0;
 S z,corr;z.u=logl(2);R left=-1;
 cout<<setprecision(18)<<"p,left,right,F,B,loss,marginB,slack,m\n";
 for(I L=2;L<=top;L+=B){
  I H=min(top+1,L+B);fill(f.begin(),f.end(),1);fill(g.begin(),g.end(),1);
  for(I q:primes){
   if(q*q>2*H)break;
   for(I j=max(q*q,((L+q-1)/q)*q);j<H;j+=q)f[j-L]=0;
   if(q==2)continue;
   for(I j=max((q*q+1)/2,L+((q+1)/2-L%q+q)%q);j<H;j+=q)g[j-L]=0;
  }
  for(I j=L;j<H;j++){
   R w=g[j-L]?logl(2*j-1):0;
   if(j<=N+1){
    I p=j-1;
    R right=z.d()+(w?p*w/(2*p+1):0)-.5L-1/(8.L*p*(p+1)*(2*p+1));
    if(p>=13 && left>=0 && right<=0)
      cases.push_back({p,(5*p+3)/4,(3*p+1)/2,left,right,z,{},{}});
    left=right;
   }
   R d=w-(f[j-L]?2*logl(j):0);
   if(d>0){add(z.u,corr.u,d);add(z.a,corr.a,d/j);}else if(d<0){add(z.v,corr.v,-d);add(z.b,corr.b,-d/j);}
   if(m1<cases.size()&&cases[m1].x-1==j) cases[m1++].join=z;
   if(m2<cases.size()&&cases[m2].x==j) cases[m2++].first=z;
   if(m3<cases.size()&&cases[m3].y-1==j){
    auto &c=cases[m3++];I p=c.p,x=c.x,y=c.y;
    S a=c.join-c.start,b=z-c.join,h=z-c.first;
    R rt=sqrtl(p),F=rt/2*(a.r()-a.d()/x)+rt/6*(a.d()*(1.L/x-1.L/y)+b.r()-b.d()/y);
    R m=min(h.u,h.v),loss=m>0?rt/6*m*(h.b/h.v-h.a/h.u):0;
    R ref=F+loss;
    cout<<p<<','<<c.left<<','<<c.right<<','<<F<<','<<ref<<','<<loss<<','<<ref-.0233L<<','<<2*(ref-.0233L)/3-loss<<','<<m<<'\n';
   }
  }
 }
 assert(m3==cases.size()&&m1==m3&&m2==m3);
}
