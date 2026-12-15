// Extrae los autómatas de los dominios y de los tramos. Los datos
// producidos son propuestas y su exhaustividad se verifica en Lean.
#define main principalPerfiles
#include "cobertura.cpp"
#undef main
#define main principalFactores
#include "factores.cpp"
#undef main

static void escribir(const Automata& d) {
    cout << " " << d.size();
    for(const auto& v:d) cout << " " << int(v.acepta)
        << " " << v.sig[0] << " " << v.sig[1] << " " << v.sig[2];
}

int main(int argc, char**argv) {
    if(argc!=3) return 1;
    ifstream p(argv[1]);
    string t;
    while(p>>t) {
        int n=0;
        Automata d;
        if ('0' <= t[0] && t[0]<='9') {
            Clase z{};
            z[0]=stoi(t);
            p>>z[1]>>z[2]>>z[3]>>z[4]>>n;
            d=dominio(z);
        } else {
            string r;
            p>>r>>n;
            d=producto(orientacion(t),expresion(r));
        }
        exigir(n>0 && bool(p),"Faltan perfiles");
        for(int i=0;i<n;++i) exigir(bool(p>>t),"Lista truncada");
        cout<<"d";
        escribir(d);
        cout<<"\n";
    }
    ifstream f(argv[2]);
    while(getline(f,t)) if(t.compare(0,5,"caso ")==0) {
        istringstream r(t);
        string op,tipo,perm;
        int n;
        exigir(bool(r>>op>>n>>tipo>>perm),"Cabecera inválida");
        Caso caso(n,tipo,perm);
        cout<<"c";
        for (const auto& x:caso.base) escribir(x);
        cout<<"\n";
    }
    return !(p.eof() && f.eof());
}
