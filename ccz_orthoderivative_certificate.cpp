// Independent exhaustive orthoderivative certificate for G_1 and H_1.
// Compile: g++ -O3 -std=c++17 ccz_orthoderivative_certificate.cpp -o certificate
// Run: ./certificate [3|5]
#include <bits/stdc++.h>
using namespace std;
int m,K,N,mask,modpoly,n; vector<uint8_t> multab,traces;
inline int mul(int a,int b){return multab[a*K+b];}
int powf(int a,int k){int r=1;while(k){if(k&1)r=mul(r,a);a=mul(a,a);k>>=1;}return r;}
int gfmult(int a,int b){int r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&K)a^=modpoly;}return r;}
inline int pack(int x,int y,int z){return x|(y<<m)|(z<<(2*m));}
inline void unpack(int v,int &x,int &y,int &z){x=v&mask;y=(v>>m)&mask;z=(v>>(2*m))&mask;}
int fun(int v,int i,int kind){int x,y,z;unpack(v,x,y,z);int X=powf(x,1<<i),Y=powf(y,1<<i),Z=powf(z,1<<i);if(kind==0)return pack(mul(X,x)^mul(X,z)^mul(y,Z),mul(X,z)^mul(Y,y),mul(x,Y)^mul(Y,z)^mul(Z,z));return pack(mul(X,x)^mul(x,Y)^mul(y,Z),mul(x,Y)^mul(Z,z),mul(X,z)^mul(Y,y)^mul(Y,z));}
vector<int> orthoderivative(int i,int kind){
 vector<int> f(N),out(N,0);for(int x=0;x<N;x++)f[x]=fun(x,i,kind);
 for(int u=1;u<N;u++){
  int cols[15],rows[15]={},eqs[15]={},base[15]={};
  for(int j=0;j<n;j++)cols[j]=f[u^(1<<j)]^f[u]^f[1<<j];
  for(int j=0;j<n;j++){
   int x,y,z;unpack(cols[j],x,y,z);
   for(int k=0;k<n;k++){
    int kk=1<<(k%m);
    int bit=k/m==0?traces[mul(kk,x)]:k/m==1?traces[mul(kk,y)]:traces[mul(kk,z)];
    if(bit)eqs[j]|=1<<k;
   }
  }
  int rank=0;
  for(int j=0;j<n;j++){int row=eqs[j];while(row){int k=31-__builtin_clz((unsigned)row);if(base[k])row^=base[k];else{base[k]=row;rank++;break;}}}
  if(rank!=n-1){cerr<<"Unexpected rank: "<<m<<" "<<i<<" "<<kind<<" "<<u<<" "<<rank<<"\n";exit(2);}
  int missing=-1;for(int k=0;k<n;k++)if(!base[k]){missing=k;break;}
  int v=1<<missing;for(int k=0;k<n;k++)if(base[k] && (__builtin_popcount((unsigned)(base[k]&v))&1))v^=1<<k;
  out[u]=v;
 }
 return out;
}
int delta(const vector<int>& pi){
 vector<uint8_t> seen(N,0);vector<int> counts(N,0),touched;int maximum=0;
 for(int u=1;u<N;u++){
  if(seen[u])continue;
  int a,b,c;unpack(u,a,b,c);
  for(int t=1;t<K;t++)seen[pack(mul(t,a),mul(t,b),mul(t,c))]=1;
  touched.clear();int current=0;
  for(int x=0;x<N;x++){
   int w=pi[x]^pi[x^u];if(counts[w]++==0)touched.push_back(w);
   current=max(current,counts[w]);
  }
  maximum=max(maximum,current);
  for(int w:touched)counts[w]=0;
 }
 return maximum;
}
int main(int argc,char**argv){m=argc>1?atoi(argv[1]):3;if(m!=3&&m!=5){cerr<<"Use m=3 or 5\n";return 1;}
 modpoly=m==3?0b1011:0b100101;K=1<<m;mask=K-1;n=3*m;N=1<<n;
 multab.assign(K*K,0);traces.assign(K,0);
 for(int a=0;a<K;a++)for(int b=0;b<K;b++)multab[a*K+b]=gfmult(a,b);
 for(int a=0;a<K;a++){int t=a,r=0;for(int j=0;j<m;j++){r^=t;t=mul(t,t);}if(r!=0&&r!=1){cerr<<"Bad trace\n";return 2;}traces[a]=r;}
 for(int i=1;i<m;i++)for(int kind=0;kind<2;kind++){
  int ans=delta(orthoderivative(i,kind));cout<<"m="<<m<<" i="<<i<<" "<<(kind==0?"G_1":"H_1")<<" Delta="<<ans<<endl;
 }
}
