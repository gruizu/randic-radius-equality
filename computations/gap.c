#include <stdio.h>
#include <string.h>
#include <math.h>
int n,adj[32][32];
int conn_without(int a,int b){int seen[32]={0},st[32],sp=0;seen[0]=1;st[sp++]=0;int c=1;while(sp){int x=st[--sp];for(int y=0;y<n;y++)if(adj[x][y]&&!seen[y]&&!((x==a&&y==b)||(x==b&&y==a))){seen[y]=1;c++;st[sp++]=y;}}return c==n;}
int main(){char s[256];double best=1e9;char bs[256]="";long cnt=0;
while(fgets(s,256,stdin)){int L=strlen(s);while(L&&s[L-1]=='\n')s[--L]=0;n=s[0]-63;memset(adj,0,sizeof adj);int p=1,val=0,nb=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){if(nb==0){val=s[p++]-63;nb=6;}nb--;if((val>>nb)&1)adj[i][j]=adj[j][i]=1;}
 int d[32]={0},m=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i]+=adj[i][j];for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)m+=adj[i][j];
 if(m-n+1<2)continue;int bridge=0;for(int i=0;i<n&&!bridge;i++)for(int j=i+1;j<n;j++)if(adj[i][j]&&!conn_without(i,j)){bridge=1;break;}
 if(!bridge)continue;cnt++;
 int dist[32][32];for(int i=0;i<n;i++)for(int j=0;j<n;j++)dist[i][j]=(i==j)?0:(adj[i][j]?1:99);
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(dist[i][k]+dist[k][j]<dist[i][j])dist[i][j]=dist[i][k]+dist[k][j];
 int rad=99;for(int i=0;i<n;i++){int e=0;for(int j=0;j<n;j++)if(dist[i][j]>e)e=dist[i][j];if(e<rad)rad=e;}
 double R=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j])R+=1/sqrt((double)d[i]*d[j]);
 if(R-rad<best){best=R-rad;strcpy(bs,s);}
}
printf("graphs(k>=2,bridge)=%ld min R-rad=%.6f at %s\n",cnt,best,bs);}
