// Renormalised fluid Rosen process. Grid 0..N-1 (N = 2^lg), real masses m. One octave: fill n in [N/2,N) greedily so that
// cum(n) = 1/2 sum_{a+b<=n} m_a m_b >= n, then coarsen by 2 (mass / sqrt2, odd cells split).
// build: g++ -O3 rescaled.cpp -o rescaled
// usage: rescaled LG OCTAVES MODE [PAR] [SEED] [EVERY]; README numbers: rescaled 18 1000 1 0.003 SEED
// MODE 0: smooth start. MODE 1: random clusters, relative gap PAR. MODE 2: start from terms in seq.txt, positions scaled by PAR.
#include <bits/stdc++.h>
using namespace std; typedef complex<double> cd; typedef vector<double> vd;
void fft(vector<cd>&a,bool inv){int n=a.size();static vector<cd> w;if((int)w.size()!=n/2){w.resize(n/2);for(int i=0;i<n/2;i++)w[i]=polar(1.0,-2*M_PI*i/n);}
 for(int i=1,j=0;i<n;i++){int b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j)swap(a[i],a[j]);}
 for(int l=2;l<=n;l<<=1){int s=n/l,h=l/2;for(int i=0;i<n;i+=l)for(int k=0;k<h;k++){cd t=w[k*s];if(inv)t=conj(t);t*=a[i+k+h];a[i+k+h]=a[i+k]-t;a[i+k]+=t;}}
 if(inv)for(auto&x:a)x/=n;}
int main(int c,char**v){int lg=atoi(v[1]);int oct=atoi(v[2]);int mode=atoi(v[3]);double par=c>4?atof(v[4]):0;unsigned seed=c>5?atoi(v[5]):1;int every=c>6?atoi(v[6]):1;
 long N=1L<<lg,H=N/2;vd m(N,0.0);mt19937 rng(seed);uniform_real_distribution<double>U(0,1);
 auto M0=[](double t){return t<=0?0:2*sqrt(2*t/M_PI);};
 // smooth start, optionally clustered with relative gap par (random cluster positions)
 for(long n=0;n<H;n++) m[n]=M0(n+0.5)-M0(max(0.0,n-0.5));
 if(mode==1){ vd q(N,0.0); double t=0; long last=0; q[0]=m[0]; double acc=0; double nxt=2; for(long n=1;n<H;n++){acc+=m[n]; if(n>=nxt){q[n]=acc;acc=0;nxt=n+max(1.0,par*n*(0.5+U(rng)));}} q[H-1]+=acc; m=q; }
 if(mode==2){ // read true sequence from file of integers up to 2^k : par = scale (position multiplier)
  fill(m.begin(),m.end(),0.0); ifstream f("seq.txt"); double a; while(f>>a){double x=a*par; if(x<H-1){long i=(long)x;double fr=x-i; m[i]+=(1-fr)*sqrt(par);m[i+1]+=fr*sqrt(par);}} }
 for(int o=0;o<oct;o++){
  vector<cd> F(2*N);for(long i=0;i<H;i++)F[i]=m[i];fft(F,false);for(auto&x:F)x*=x;fft(F,true);
  vd r(N);for(long i=0;i<N;i++)r[i]=0.5*F[i].real();
  double cum=0;for(long i=0;i<H;i++)cum+=r[i];
  double mx=0,sum=0,ins=0;long K=0,lastn=H,mg=0;double e0=cum-(H-1);
  for(long n=H;n<N;n++){cum+=r[n];double d=n-cum; if(d>0){double x=d/m[0];m[n]=x;K++;ins+=x;cum+=d;long L=N-n;double*rp=&r[n];const double*mp=&m[0];for(long b=1;b<L&&b<n;b++)rp[b]+=x*mp[b]; mg=max(mg,n-lastn);lastn=n;}
   double e=cum-n;mx=max(mx,e);sum+=e;}
  mg=max(mg,N-lastn); double tot=0;for(double x:m)tot+=x;
  if(o%every==0||o==oct-1){printf("%d maxE/x=%.3e meanE/x=%.3e maxgap/x=%.4f frac=%.4f M/M0=%.5f e0=%.2f cells(meanE)=%.1f\n",o,mx/N,sum/H/(0.75*N),mg/(double)N,K/(double)H,tot/M0(N),e0,sum/H);fflush(stdout);}
  vd q(N,0.0);for(long i=0;i<N;i++){double x=m[i]/sqrt(2.0);if(i%2==0){if(i/2<H)q[i/2]+=x;}else{q[i/2]+=x/2;if(i/2+1<H)q[i/2+1]+=x/2;else q[i/2]+=x/2;}}
  m=q;}
}
