#include <stdio.h>
#include <string.h>
#include <math.h>
int main(){char s[256];int adj[32][32];long cnt=0,bad=0,eqR=0,eqH=0,tight=0;double minslack=1e9;char minstr[256]="";
while(fgets(s,256,stdin)){int L=strlen(s);while(L&&(s[L-1]=='\n'))s[--L]=0;int n=s[0]-63;int k=0,bit=0;memset(adj,0,sizeof adj);
 int p=1,val=0,nb=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){if(nb==0){val=s[p++]-63;nb=6;}nb--;if((val>>nb)&1){adj[i][j]=adj[j][i]=1;}}
 int d[32]={0};for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i]+=adj[i][j];
 int dist[32][32];for(int i=0;i<n;i++)for(int j=0;j<n;j++)dist[i][j]=(i==j)?0:(adj[i][j]?1:99);
 for(int m=0;m<n;m++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(dist[i][m]+dist[m][j]<dist[i][j])dist[i][j]=dist[i][m]+dist[m][j];
 int rad=99;for(int i=0;i<n;i++){int e=0;for(int j=0;j<n;j++)if(dist[i][j]>e)e=dist[i][j];if(e<rad)rad=e;}
 double H=0,R=0;int m=0,maxd=0;for(int i=0;i<n;i++){if(d[i]>maxd)maxd=d[i];for(int j=i+1;j<n;j++)if(adj[i][j]){m++;H+=2.0/(d[i]+d[j]);R+=1/sqrt((double)d[i]*d[j]);}}
 int evenpath=(n%2==0&&n>=4&&m==n-1&&maxd<=2);cnt++;
 if(!evenpath){double sl=H-rad; if(sl<minslack-1e-12 && !(n<=2) && !(m==n && maxd==2 && n%2==0)){minslack=sl;strcpy(minstr,s);} if(sl<-1e-9){bad++;if(bad<10)printf("BAD %s H=%f rad=%d\n",s,H,rad);} if(fabs(sl)<1e-9)eqH++;}
 if(fabs(R-rad)<1e-9){eqR++;printf("EQR %s n=%d m=%d\n",s,n,m);}
}
printf("total=%ld bad=%ld eqH=%ld eqR=%ld minslack(non-cycle)=%f at %s\n",cnt,bad,eqH,eqR,minslack,minstr);}
