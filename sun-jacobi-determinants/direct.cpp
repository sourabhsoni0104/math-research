// Independent check using ordinary modular row elimination.
// Pair each index x with -x to reduce to the two eigenspaces of reversal.
#include <cstdio>
#include <vector>
using namespace std;
constexpr int p=1823, n=3*p, d=(n-3)/2;
int power(int x,int e,int q){
    int y=1;
    for(;e;e>>=1,x=x*x%q) if(e&1)y=y*x%q;
    return y;
}
int leg(int x,int q){
    int t=power(x%q,(q-1)/2,q);
    return t==q-1?-1:t;
}
int entry(int j,int k){
    int x=j*j+5*j*k+5*k*k;
    return leg(x,3)*leg(x,p);
}
template<int q> int det(int s){
    vector<int> a(d*d);
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)
        a[i*d+j]=(entry(i+2,j+2)+s*entry(i+2,n-2-j)+q)%q;
    int r=1;
    for(int k=0;k<d;k++){
        int l=k;
        while(l<d && a[l*d+k]%q==0)++l;
        if(l==d)return 0;
        if(l!=k){
            for(int j=k;j<d;j++) swap(a[l*d+j],a[k*d+j]);
            r=q-r;
        }
        auto t=&a[k*d];
        r=r*(t[k]%q)%q;
        int inv=power(t[k]%q,q-2,q);
        for(int j=k;j<d;j++)t[j]=(t[j]%q)*inv%q;
        for(int i=k+1;i<d;i++){
            auto u=&a[i*d];
            int f=(q-u[k]%q)%q;
            // Reset after 256 updates, keeping all accumulators below 2^31.
            if((k&255)==255){
                for(int j=k+1;j<d;j++)u[j]=(u[j]+f*t[j])%q;
            }else if(f){
                for(int j=k+1;j<d;j++)u[j]+=f*t[j];
            }
        }
    }
    return r;
}
template<int q> void show(){
    int a=det<q>(1),b=det<q>(-1);
    printf("mod %d: even %d, odd %d, determinant %d, Legendre symbol %d\n",q,a,b,a*b%q,leg(a*b,q));
}
int main(){show<3>();show<p>();}
