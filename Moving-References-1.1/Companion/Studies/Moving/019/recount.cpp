#include <cmath>
#include <iostream>
#include <fstream>
using namespace std;
using R=long double;
R v[100002],h[100002],prefix[100002];
bool prime(int n){
 if(n<2)return false;
 for(int d=2;d*d<=n;++d)if(n%d==0)return false;
 return true;
}
R change(R ref0,R ref1,R ref2,R value,int i){
 return -2*(value-ref1)*((ref2-ref1)-(ref1-ref0))/(i+1);
}
int main(){
 R sum=0;
 for(int i=1;i<=100001;i++){
 sum+=v[i-1]; h[i]=sum/i;
 v[i]=v[i-1]+((prime(i)?logl(i):0)-1)/(2*i);
 }
 for(int i=1;i<=100000;i++)prefix[i]=prefix[i-1]+change(h[i-1],h[i],h[i+1],v[i],i);
 cout<<"start,first_prime,first_reversal,last_reversal,reversals,segments\n";
 for(int a=1;a<=100000;a++){
 R prev=v[a-1],cur=prev,total=prev,b=0;
 int first=0,last=0,num=0,fp=0,seg=0;
 for(int i=a;i<=(a<=10000?10000:min(a+255,100000));++i){
 if(!fp&&prime(i))fp=i;
 total+=v[i];R next=total/(i-a+2);
 b+=change(prev,cur,next,v[i],i);prev=cur;cur=next;
 if(b>0&&prefix[i]<prefix[a-1]){
 if(!first)first=i;
 if(!last||last!=i-1)seg++;
 last=i;num++;
 }
 }
 if(first)cout<<a<<","<<fp<<","<<first<<","<<last<<","<<num<<","<<seg<<"\n";
 }
}
