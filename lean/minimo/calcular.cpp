// Construye una función potencial para la palabra testigo.
// El verificador de Lean comprobará por separado todas sus desigualdades.
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <cassert>
using namespace std;
using byte_t = unsigned char;
using Control = array<array<vector<pair<int,int>>, 4>,2>;
int main(int argc, char **argv) {
    int m; string x, y, w = "44"; if (!(cin >> m >> x >> y)) return 1;
    if (m%2!=1 || x.size()!=y.size()+1 || int(x.size()+y.size())!=m) return 1;
    for (size_t i=0;i<x.size();i++) {
        w+=x[i];
        if (i<y.size()) w+=y[i];
    }
    w+="44";
    const size_t n=w.size(), N=2*n+1, total=N*N*N;
    vector<Control> go(N);
    for (size_t k=0;k<n;k++) for (int p=0;p<=1;p++) {
        int r=w[k]-'0'; assert(1<=r && r<=4);
        for (int h=1;h<=min(3,r);h++) {
            auto& q=go[2*k+p][k%2][h];
            q.emplace_back(!p && h==r,0);
            if (p || h==r || r==4) q.emplace_back(2-p,1);
        }
    }
    // Plano de cada una de las cinco cifras de la función potencial.
    vector<int> cost(total,10000000);
    cost[0]=0;
    int lin[2]={};
    for (size_t t=0;t<total;t++) {
        if (cost[t]>=10000000) continue;
        size_t a=t%N,b=t/N%N,c=t/N/N;
        auto push = [&](size_t i,size_t j,int p,int q,int r,int s) {
            for (int h=1;h<=3;h++)
            for (auto [di,f] : go[i][p][h]) for (auto [dj,g] : go[j][q][h])
            if (f+g) {
                size_t u=t+di*r+dj*s;
                assert(u>t && u<cost.size());
                cost[u]=min(cost[u],cost[t]+f+g-1);
            }
        };
        push(a,b,0,0,1,N);
        push(a,c,1,0,1,N*N);
        push(b,c,1,1,N,N*N);
        if (cost[t]<18) lin[0]++;
        if (cost[t]<10000000) lin[1]++;
    }
    cout<<"Palabra con bordes: "<<w<<"\nMinimo bruto "<<cost.back()<<" (neto "<<cost.back()-3<<"), "<<lin[1]<<" estados, "<<lin[0]<<" no nulos de "<<total<<"\n";
    if (argc==2) {
        ofstream out(argv[1],ios::binary);
        if (!out) return 1;
        for (int b=0;b<5;b++) {
            vector<byte_t> bits((total+7)/8,0);
            for (size_t t=0;t<total;t++) if ((max(0,18-cost[t])>>b)&1) bits[t/8]|=(1<<(t%8));
            out.write(reinterpret_cast<const char*>(bits.data()),bits.size());
        }
        if(!out) return 1;
    }
    return 0;
}
