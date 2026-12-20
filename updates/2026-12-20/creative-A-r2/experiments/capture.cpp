// Look for certificates of infinite congruence families. No cutoff on b.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Int = int64_t;
constexpr int B=384, L=24;
struct Arc { int a, g, c; };
int bound, n, maxg, support;
vector<Arc> nxt[B];
bool sqr[B][2*B];
vector<int> primes;
int inv[B][B];
Arc w[L];
Int raw=0, tested=0, captured=0, prefiltered=0;
Int inverse(Int a, Int m) {
    Int b=m, x=1, y=0;
    while(b) { Int q=a/b; a-=q*b; x-=q*y; swap(a,b); swap(x,y); }
    assert(a==1); return (x%m+m)%m;
}
bool link(Arc u, Arc v) {
    // u.a * d^2 + u.g * v.g * v.c == 0 (mod 2*v.a), d odd.
    int m=2*v.a;
    int t = (int)(((Int)u.g*v.g*v.c) % m);
    if(u.a%2==0) {
        if(t%2) return false;
        int z=(v.a-(t/2)*inv[v.a][u.a/2]%v.a)%v.a;
        return sqr[v.a][z+(1-z%2)*v.a];
    }
    int z=(v.a-(t%v.a)*inv[v.a][u.a]%v.a)%v.a;
    if((u.a*z+t)%m) z+=v.a;
    return sqr[v.a][z];
}
bool can_hit(int p) {
    // With p absent from g, zero is absorbing until the next p division.
    for(int j=0;j<n;j++) {
        Arc u=w[j];
        if(u.a%p==0 || u.c%p==0) continue;
        int x=((-u.g*u.c)*((p+1)/2)%p+p)%p;
        for(int i=j;;i=(i+1)%n) {
            Arc v=w[i];
            int r=x+v.g*v.c;
            if(v.a%p==0) {
                if(r%p==0) return true;
                break;
            }
            x=(Int)x*r*inv[p][v.a]%p*inv[p][v.g]%p;
            if(!x) break;
        }
    }
    return false;
}
bool survives(int p, int j, int repetitions) {
    // Replay x_j = -g_j*c_j/2. Insufficient precision counts as survival.
    Int m=p;
    for(int k=0;k<n*repetitions;k++) {
        Arc v=w[(j+k)%n];
        for(int t=v.a*v.g;t%p==0;t/=p)
            if(m<=1000000000/p) m*=p;
    }
    Int x=((-(Int)w[j].g*w[j].c*((m+1)/2))%m+m)%m;
    for(int k=0;k<n*repetitions;k++) {
        Arc v=w[(j+k)%n];
        Int r=x+v.g*v.c, d=v.a*v.g;
        if(v.a%p==0 && x%p==0) return false;
        Int f=1;
        while(d%p==0) { f*=p; d/=p; }
        if(m<=f) return true;
        if((v.a%p==0 && r%f) || (x*r)%f) return false;
        m/=f;
        x=(x*r/f)%m*inverse(d,m)%m;
    }
    return w[j].a%p!=0 || x%p!=0;
}
bool captured_at(int p) {
    for(int j=0;j<n;j++) if(survives(p,j,4)) return true;
    return false;
}
void inspect() {
    raw++;
    for(int i=1;i<n;i++) if(w[0].a==w[i].a)
        for(int k=0;k<n;k++) {
            Arc u=w[k], v=w[(i+k)%n];
            if(u.a!=v.a || u.g!=v.g) {
                if(make_pair(u.a,u.g)>make_pair(v.a,v.g)) return;
                break;
            }
        }
    tested++;
    int active[B], r=0;
    for(int p:primes) {
        bool has=false, loss=false;
        for(int i=0;i<n;i++) {
            has |= w[i].a%p==0;
            loss |= w[i].g%p==0;
        }
        if(!has && !loss) continue;
        if(!loss && !can_hit(p)) return;
        active[r++]=p;
    }
    prefiltered++;
    for(int i=0;i<r;i++) if(!captured_at(active[i])) return;
    captured++;
    cout<<"local candidate";
    for(int i=0;i<n;i++) cout<<" "<<w[i].a<<"/"<<w[i].g;
    cout<<endl;
}
void walk(int k, int a) {
    if(k>0 && k==n) { if(a==w[0].a && link(w[n-1],w[0])) inspect(); return; }
    for(Arc v:nxt[a]) {
        if(v.c<(k?w[0].a:a)) continue;
        if(k+1==n && v.c!=w[0].a) continue;
        if(k && !link(w[k-1],v)) continue;
        w[k]=v;
        walk(k+1,v.c);
    }
}
int main(int argc,char **argv) {
    assert(argc==5);
    n=atoi(argv[1]); bound=atoi(argv[2]); maxg=atoi(argv[3]); support=atoi(argv[4]);
    assert(n>=2 && n<=L && bound<B && maxg<B && support<B);
    for(int p=3;p<=support;p+=2) {
        bool ok=true; for(int j=2;j*j<=p;j++) if(p%j==0) ok=false;
        if(ok) primes.push_back(p);
    }
    reverse(primes.begin(),primes.end());
    for(int a=2;a<B;a++) {
        for(int i=1;i<B;i++) if(gcd(i,a)==1) inv[a][i]=inverse(i,a);
        for(int i=1;i<2*a;i+=2) sqr[a][i*i%(2*a)]=true;
    }
    auto smooth=[](int a) {
        while(!(a%2)) a/=2;
        for(int p:primes) while(a%p==0) a/=p;
        return a==1;
    };
    for(int a=2;a<=bound;a++) if(smooth(a))
        for(int c=2;c<=bound && c<2*a;c++) if((a+c)%2 && smooth(c) && gcd(a,c)==1)
            for(int g=1;g<=maxg && g*c<2*a;g+=2)
              if(gcd(g,a)==1 && smooth(g)) {
                bool ok=true;
                for(int p:primes) if(c%p==0) {
                    int e=0; for(int t=g;t%p==0;t/=p) e++;
                    if(e%2) ok=false;
                }
                if(ok) nxt[a].push_back({a,g,c});
              }
    for(int a=2;a<=bound;a++) walk(0,a);
    cout<<"length "<<n<<" maximal a "<<bound<<" maximal g "<<maxg<<" support <= "<<support
        <<" closed "<<raw<<" modulo rotation "<<tested<<" first-hit "<<prefiltered
        <<" passed odd capture test "<<captured<<endl;
}
