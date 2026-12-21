// Candidate search for periodic trapping balls (not used in a proof).
#include <bits/stdc++.h>
using namespace std;
constexpr int M=305;
struct Edge{int x,y,g; vector<int> next;};
vector<Edge> es;
vector<int> start[M],fac[M];
int iv[M][M],high,cap,per,limit;
int W[70],a[70],g[70],largest;
long long totals[70],endings,passes[4];
bool ok[70][M];
int first[M],lastpos[M];
inline bool possible(int p,int l,int r,bool crit) {
  // l..r-1 contain no p-letters. Require output at r = -g_r a_{r+1} mod p.
  for(int v=1;v<p;v++) {
    int x=v; bool met=false;
    for(int j=l;j<r;j++){
      int c=g[j]*a[j+1];
      met|=(2*x+c)%p==0;
      x=(x*(x+c)%p)*iv[p][a[j]*g[j]%p]%p;
      if(!x)break;
    }
    if(x && (!crit||met) && (x+g[r]*a[r+1])%p==0)return true;
  }
  return false;
}
inline bool units(int p,int k,int len,bool crit){
  // Start at precision p^k. Keep extra digits gained before a later division.
  int m=1;while(k--)m*=p;
  int ceiling=m; while(ceiling<100000)ceiling*=p;
  // try balls, requiring each step to retain one digit
  for(int b=1;b<m;b++) if(b%p){
     int x=b,prec=m; bool critical=false;
     for(int j=0;j<len;j++){
       int u=a[j]*g[j], c=g[j]*a[j+1],q=1;
       while(u%p==0){u/=p;q*=p;}
       if(prec<=q || (x+c)%q || (x+c)/q%p==0)break;
       int z=gcd(2*x+c,prec);
       if(z>1)critical=true;
       // A change by t*prec changes the numerator by
       // t*prec*(2*x+c+t*prec). Capping by a p-power is conservative.
       prec=min<long long>(ceiling,1LL*(prec/q)*z);
       long long y=1LL*x*((x+c)/q)%prec;
       while(y%u)y+=prec;
       x=y/u%prec;
       if(j==len-1 && (!crit || critical) && x%m==b && prec>=m) return true;
     }
  }
  return false;
}
void finish(){
  endings++;
  vector<int> primes;
  for(int i=0;i<per;i++) {
    a[per+i]=a[i];g[per+i]=g[i]; for(int p:fac[a[i]]) if(i==first[p])primes.push_back(p);
  }
  a[per*2]=a[0];g[per*2]=g[0];
  sort(primes.rbegin(),primes.rend());
  for(int p:primes) if(p>2){
    bool flag=false; int s=first[p];
    for(int j=s+1;j<=first[p]+per;j++)if(a[j]%p==0){
      if(!possible(p,s+1,j,false))return;
      if(!flag && possible(p,s+1,j,true))flag=true;
      s=j;
    }
    if(!flag)return;
  }
  passes[0]++;
  for(int p:primes) if(p>2){
    // determine if one ball with nonexpanding image exists after rotating
    bool flag=false;
    for(int s=1;s<=per && !flag;s++) if(a[s-1]%p==0){
      rotate(a,a+s,a+per);rotate(g,g+s,g+per);a[per]=a[0];
      for(int k=1,pk=p;pk<10000;pk*=p,k++) if(units(p,k,per,false)){flag=true;break;}
      rotate(a,a+per-s,a+per);rotate(g,g+per-s,g+per);a[per]=a[0];
    }
    if(!flag)return;
  }
  passes[1]++;
  for(int i=0;i<per;i++)cout<<a[i]<<"/"<<g[i]<<" ";
  cout<<flush;
  bool flag=false;
  for(int s=1;s<=per && !flag;s++){
    rotate(a,a+s,a+per);rotate(g,g+s,g+per);a[per]=a[0];
    for(int k=1;k<=13;k++) if(units(2,k,per,false)){flag=true;break;}
    rotate(a,a+per-s,a+per);rotate(g,g+per-s,g+per);a[per]=a[0];
  }
  cout<<(flag?"DYADIC":"failed 2")<<endl;
  if(flag)passes[2]++;
}
int quad[M][M];
void rec(int i,int idx){
  const auto &e=es[idx];
  if(e.y>largest||idx>W[0]||(i==per-1 && (e.y!=largest||!binary_search(e.next.begin(),e.next.end(),W[0]))))return;
  W[i]=idx;a[i]=e.x;g[i]=e.g;a[i+1]=e.y;
  // restrict to cancellations coprime to all letters
  for(int j=0;j<i;j++) if((e.g!=1&&gcd(e.g,a[j])!=1)||(g[j]!=1&&gcd(g[j],e.x)!=1))return;
  for(int p:fac[e.x])if(p>2 && lastpos[p]>=0 && !possible(p,lastpos[p]+1,i,false))return;
  totals[i]++;
  int sav[10],m=0;
  for(int p:fac[e.x]){
    sav[m++]=lastpos[p];
    if(lastpos[p]<0)first[p]=i;
    lastpos[p]=i;
  }
  if(i+1==per)finish();
  else {
    auto &n=e.next;
    auto it=n.begin(),to=n.end();
    if(i+2==per){
      it=lower_bound(it,to,largest,[](int idx,int y){return es[idx].y<y;});
      to=upper_bound(it,to,largest,[](int y,int idx){return y<es[idx].y;});
    }
    for(;it!=to;++it)rec(i+1,*it);
  }
  m=0; for(int p:fac[e.x])lastpos[p]=sav[m++];
}
int main(int argc,char**argv){
 if(argc!=5)return 1;
 high=atoi(argv[1]);cap=atoi(argv[2]);per=atoi(argv[3]);limit=atoi(argv[4]);
 assert(2<=high&&high<M&&per>=2&&per<34&&limit>=1&&limit<=31);
 fill(lastpos,lastpos+M,-1);
 for(int p=2;p<=high;p++)if(fac[p].empty()){
    for(int j=p;j<=high;j+=p)fac[j].push_back(p);
    for(int j=1;j<p;j++)for(int k=1;k<p;k++) if(j*k%p==1)iv[p][j]=k;
 }
 for(int x=2;x<=high;x++)if(fac[x].back()<=cap){
  for(int y=2;y<=high && y<2*x;y++)if((x+y)%2 && fac[y].back()<=cap && gcd(x,y)==1)
   for(int h=1;h<=limit&&h*y<2*x;h+=2)if(gcd(x*y,h)==1){
     start[x].push_back(es.size());
     es.push_back({x,y,h,{}});
   }
 }
 for(auto &e:es){
  int m=2*e.y;
  bool reach[2*M]={};
  for(int d=1;d<m;d+=2)reach[(m-e.x*d*d%m)%m]=true;
  for(int id:start[e.y]){
    const auto &f=es[id];if(reach[e.g*f.g*f.y%m])e.next.push_back(id);
  }
 }
 for(largest=2;largest<=high;largest++){
   for(auto idx:start[largest]){W[0]=idx;rec(0,idx);}
   if(largest%10==0 || largest==high){
    cerr<<largest<<" ["<<clock()/1e6<<"s] prefixes:";
    for(int j=0;j<per;j++)cerr<<" "<<totals[j];
    cerr<<" completed "<<endings<<" critical "<<passes[0]<<" odd "<<passes[1]<<" all "<<passes[2]<<endl;
   }
 }
}
