/* Exhaustive check: for every connected graph read as graph6 on stdin,
   report graphs with R(G) = rad(G) and graphs violating Ilic's R(G) >= rad(G)
   (other than even paths). Bitset BFS; n <= 16. */
#include <stdio.h>
#include <string.h>
#include <math.h>
int main(){char s[64];unsigned short nb[16];long cnt=0,eq=0,viol=0;double minslack=1e9;char minstr[64]="";
while(fgets(s,64,stdin)){int L=strlen(s);while(L&&s[L-1]=='\n')s[--L]=0;int n=s[0]-63;memset(nb,0,sizeof nb);
 int p=1,val=0,b=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){if(b==0){val=s[p++]-63;b=6;}b--;if((val>>b)&1){nb[i]|=1u<<j;nb[j]|=1u<<i;}}
 int d[16];int m=0,maxd=0;for(int i=0;i<n;i++){d[i]=__builtin_popcount(nb[i]);m+=d[i];if(d[i]>maxd)maxd=d[i];}m/=2;
 double R=0;for(int i=0;i<n;i++){unsigned x=nb[i]&~((2u<<i)-1);while(x){int j=__builtin_ctz(x);x&=x-1;R+=1/sqrt((double)d[i]*d[j]);}}
 unsigned full=(1u<<n)-1;int rad=99;
 for(int i=0;i<n&&rad>0;i++){unsigned seen=1u<<i,fr=seen;int e=0;while(seen!=full){unsigned nf=0,x=fr;while(x){int j=__builtin_ctz(x);x&=x-1;nf|=nb[j];}nf&=~seen;seen|=nf;fr=nf;e++;if(e>=rad)break;}if(e<rad)rad=e;}
 if(n==1)rad=0;
 cnt++;int evenpath=(n%2==0&&n>=4&&m==n-1&&maxd<=2);int evencycle=(m==n&&maxd==2&&n%2==0);
 if(fabs(R-rad)<1e-9){eq++;printf("EQ %s n=%d m=%d\n",s,n,m);}
 if(!evenpath){double sl=R-rad;if(sl<-1e-9){viol++;if(viol<20)printf("VIOL %s\n",s);}
   if(!evencycle && !(n<=2) && sl<minslack){minslack=sl;strcpy(minstr,s);}}
}
printf("total=%ld eq=%ld ilic_violations=%ld min(R-rad) over non-equality-family=%.9f at %s\n",cnt,eq,viol,minslack,minstr);}
