#define main original_scan
#include "scan.cpp"
#undef main
struct State{I d,e,r,s;};
State update(State b,I g,I z,I num,I den){
 I u=g*(b.d-z),v=g*(b.e-g),w=z*(b.d-z),x=z*(b.e-g);
 return {g,z,b.r+down(2*min({u,v,w,x})*num,den),b.s+up(2*max({u,v,w,x})*num,den)};
}
int main(){
 const I M=10000000000000000LL;
 I tl=0,tu=0;
 long long yes=0,none=0,holes=0,early=0,exact=0,after=0,absent=0,hits=0,skipped=0;
 ofstream f("grid.csv");f<<"start,first_allowed,last_allowed,count,actual_first_prime_length,passes_at_actual\n";
 for(int a=1;a<=N;a++){cin>>p[a];L[a]=readnum();H[a]=readnum();A[a]=readnum();B[a]=readnum();}
 static I loglo[N+1],loghi[N+1];
 for(int i=1;i<=N;i++){loglo[i]=readnum();loghi[i]=readnum();}
 for(int a=1;a<=N-63;++a){
 I denom=2LL*(a-1)*a;
 State old={a==1?0:down(tl,denom),a==1?0:up(tu,denom),0,0},local={0,0,0,0};
 I l=0,h=0;int first=0,last=0,count=0;bool allow[65]={};
 for(int j=1;j<=64;j++){
 int n=a+j-1; I od=2LL*n*(n+1),ld=2*j*(j+1);
 for(int opt=1;opt>=0;--opt){
 I x=opt?loglo[n]:0,y=opt?loghi[n]:0;
 I low=l+down(j*(x-M),n),high=h+up(j*(y-M),n);
 State b=update(local,down(low,ld),up(high,ld),j+1,n+1);
 State c=update(old,down(tl-j*M+x,od),up(tu-j*M+y,od),1,1);
 if(opt){
 if(b.r>0&&c.s<0){if(!first)first=j;last=j;count++;allow[j]=true;yes++;}
 else assert(b.s<=0||c.r>=0);
 }else{l=low;h=high;local=b;old=c;}
 }
 }
 int actual=0;
 for(int j=1;j<=64;j++)if(p[a+j-1]){actual=j;break;}
 if(!first)none++;
 if(first&&last-first+1!=count)holes++;
 if(!actual)skipped++;
 else if(!first)absent++;
 else if(actual<first)early++;
 else if(actual==first)exact++;else after++;
 if(allow[actual])hits++;
 f<<a<<","<<first<<","<<last<<","<<count<<","<<actual<<","<<allow[actual]<<"\n";
 tl+=L[a];tu+=H[a];
 }
 cout<<"eligible "<<yes<<" none "<<none<<" holes "<<holes<<" early "<<early<<" match "<<exact<<" after "<<after<<" absent "<<absent<<" later_than_64 "<<skipped<<" hits "<<hits<<endl;
}
