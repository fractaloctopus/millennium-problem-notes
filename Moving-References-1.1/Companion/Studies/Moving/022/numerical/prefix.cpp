#include <algorithm>
#include <iostream>
#include <fstream>
#include <cassert>
#include <string>
using namespace std;
using I=__int128;
I readnum(){string s;cin>>s;assert(cin);I x=0; for(char c:s)if(c!='-') x=x*10+c-'0';return s[0]=='-'?-x:x;}
I down(I a,I b){return a/b-(a%b<0);}
I up(I a,I b){return -down(-a,b);}
const int N=100000;
int p[N+1];I L[N+1],H[N+1],A[N+1],B[N+1];

struct State{I d,e,r,s;};
State update(State b,I g,I z,I num,I den){
 I u=g*(b.d-z),v=g*(b.e-g),w=z*(b.d-z),x=z*(b.e-g);
 return {g,z,b.r+down(2*min({u,v,w,x})*num,den),b.s+up(2*max({u,v,w,x})*num,den)};
}
int main(){
 const I M=10000000000000000LL;
 I tl=0,tu=0;
 for(int a=1;a<=N;a++){cin>>p[a];L[a]=readnum();H[a]=readnum();}
 static I loglo[N+1],loghi[N+1];
 for(int i=1;i<=N;i++){loglo[i]=readnum();loghi[i]=readnum();}
 cout<<"start,first_length,last_in_prefix,checked_through,pass_at_cut,negative_cap\n";
 for(int a=1;a<=10000;a++){
 I denom=2LL*(a-1)*a;
 State old={a==1?0:down(tl,denom),a==1?0:up(tu,denom),0,0},local={0,0,0,0};
 I l=0,h=0;int first=0,last=0,count=0;
 for(int j=1;;j++){
 int n=a+j-1; assert(n<=N);
 I od=2LL*n*(n+1),ld=2LL*j*(j+1);
 bool neg=(j>1 && local.s+max(local.d*local.d,local.e*local.e)<0);
 bool stable=n>=8 && n*M>=2*(tu+(a-1)*M+loghi[n]) && (j-1)*M>=2*loghi[n] && local.e*(4*n)<=-M && local.r>0;
 for(int opt=1;opt>=0;--opt){
 I x=opt?loglo[n]:0,y=opt?loghi[n]:0;
 I low=l+down(j*(x-M),n),high=h+up(j*(y-M),n);
 State b=update(local,down(low,ld),up(high,ld),j+1,n+1);
 State c=update(old,down(tl-j*M+x,od),up(tu-j*M+y,od),1,1);
 if(opt){
 if(b.r>0&&c.s<0){if(!first)first=j;last=j;count++;}
 else assert(b.s<=0||c.r>=0);
 }else{l=low;h=high;local=b;old=c;}
 }
 if(neg||stable){
 assert(!first||count==last-first+1);
 cout<<a<<","<<first<<","<<last<<","<<j<<","<<(last==j)<<","<<neg<<"\n";
 break;
 }
 }
 tl+=L[a];tu+=H[a];
 }
 return 0;
}
