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
int main(){
 for(int i=1;i<=N;i++){cin>>p[i];L[i]=readnum();H[i]=readnum();A[i]=readnum();B[i]=readnum();}
 ofstream out("starts.csv"),unc("uncertain.csv");
 out<<"start,first_prime,first_reversal,last_reversal,reversals,segments\n";
 for(int stage=0;stage<2;stage++){
 long long tests=0,rev=0,late=0,pre=0,active=0,un=0,far=0,episodes=0; int longest=0;
 int end=stage?N:10000;
 for(int a=stage?10001:1;a<=end;a++){
 I l=0,h=0,d=0,e=0,r=0,s=0;
 int first=0,last=0,num=0,fp=0,segments=0;
 for(int n=a;n<=min(end,a+(stage?255:9999));n++){
 ++tests;if(!fp&&p[n])fp=n;
 I j=n-a+1;
 l+=down(j*L[n],n);h+=up(j*H[n],n);
 I den=2*j*(j+1), g=down(l,den), z=up(h,den);
 I u=g*(d-z),v=g*(e-g),w=z*(d-z),x=z*(e-g);
 r+=down(2*min({u,v,w,x})*(j+1),n+1);
 s+=up(2*max({u,v,w,x})*(j+1),n+1);
 d=g;e=z;
 if(s<=0||A[n]>=B[a-1])continue;
 if(r<=0||B[n]>=A[a-1]){unc<<a<<","<<n<<"\n";un++;continue;}
 if(!first)first=n;
 if(!last||last!=n-1)segments++;
 last=n;num++;rev++;if(j>64)far++;longest=max(longest,n-a+1);
 }
 if(first){active++;episodes+=segments;if(first>fp&&fp)late++;if(!fp||first<fp)pre++;
 out<<a<<","<<fp<<","<<first<<","<<last<<","<<num<<","<<segments<<"\n";}
 }
 cout<<stage<<" windows "<<tests<<" reversals "<<rev<<" starts "<<active<<" delayed "<<late<<" before "<<pre<<" unresolved "<<un<<" beyond64 "<<far<<" longest "<<longest<<" episodes "<<episodes<<endl;
 }
return 0;
}
