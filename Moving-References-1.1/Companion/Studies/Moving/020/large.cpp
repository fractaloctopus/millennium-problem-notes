#include <iostream>
#include <cmath>
using namespace std;
using R=long double;
int main(){
 R reading=0,ss=0;
 for(int a=1;a<=99937;a++){
 R x=reading,y=ss+reading,p=reading,dp=0,d=a==1?0:y/a-ss/(a-1),r=0,b=0;
 int first=0,last=0,count=0;
 for(int j=1;j<=(a==14088?1672230:(a==99937?36302600:0));j++){
    R n=a+j-1, z=x-0.5L/n, cand=z+logl(n)/(2*n);
    R next=(cand-y/n)/(n+1),nextL=(cand-p/j)/(j+1);
    if(r+2*next*(d-next)<0 && b+2*nextL*(dp-nextL)*(j+1)/(n+1)>0){
       if(!first)first=j;
       last=j; count++;
    }
    next=(z-y/n)/(n+1);nextL=(z-p/j)/(j+1);
    r+=2*next*(d-next);b+=2*nextL*(dp-nextL)*(j+1)/(n+1);
    d=next;dp=nextL;x=z;y+=x;p+=x;
 }
 if(count)cout<<a<<","<<first<<","<<last<<","<<count<<"\n";
 ss+=reading;
 bool prime=a>=2;
 for(int u=2;u*u<=a;u++)if(a%u==0)prime=false;
 reading+=((prime?logl(a):0)-1)/(2*a);
 }
}
