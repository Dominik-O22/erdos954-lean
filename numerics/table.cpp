#include <bits/stdc++.h>
using namespace std;int main(){const long X=100000000;vector<uint16_t>r(X+1);vector<long>a;long E=0,M=0,f=0,l=0,next=10,mg=0;
for(long x=1;x<=X;x++){E+=r[x]-1;if(E<0){E=0;if(a.size())mg=max(mg,x-a.back());a.push_back(x);for(long b:a){if(b+x>X)break;r[b+x]++;}}
if(E>M){M=E;f=x;}if(E==M)l=x;if(x==next){printf("%ld A=%zu last=%ld D=%ld M=%ld f=%ld l=%ld maxgap=%ld M/x=%.2e\n",x,a.size(),a.back(),E,M,f,l,mg,(double)M/x);next*=10;}}}
