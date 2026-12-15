#include "automatas.hpp"
// Subclases con una letra o una transición ausente. El último dígito
// del código fija la última letra de X. El estado recuerda la última
// letra de cada paridad y si ya apareció una X distinta de 1.
static Automata omision(const string& tipo) {
    using Memoria = array<int,5>;
    map<Memoria,int> id;
    vector<Memoria> cola;
    auto insertar = [&](Memoria x) {
        auto [p,nueva]=id.emplace(x,int(id.size()));
        if (nueva) cola.push_back(x);
        return p->second;
    };
    insertar({0,0,0,0,0});
    Automata r;
    for (size_t i=0;i<cola.size();++i) {
        auto [lado,x,y,mayor,error]=cola[i];
        Estado u; u.acepta=!error;
        for (int c=1;c<=3;++c) {
            bool excluir=false;
            switch (tipo[0]) {
                case 'A': excluir=lado==0 && c==2; break;
                case 'B': excluir=lado==1 && c==2; break;
                case 'C': excluir=lado==1 && c==1; break;
                case 'D': excluir=lado==0 && !mayor && c==2; break;
                case 'E': excluir=lado==1 && x==1 && c==2; break;
                case 'F': excluir=lado==0 && x==1 && c==2; break;
                case 'G': excluir=lado==1 && y==1 && c==2; break;
                default: throw runtime_error("Código desconocido");
            }
            u.sig[c-1]=insertar({1-lado,lado?x:c,lado?c:y,
                mayor||(!lado&&c>1),error||excluir});
        }
        r.push_back(u);
    }
    return producto(dominio({3,3,1,tipo[1]-'0',1}),minimizar(r));
}

// Bloques consecutivos de letras de nivel 3, ignorando las otras letras.
// XX admite cualquier alternancia intermedia. XY e YX piden un solo cambio.
static Automata orientacion(const string& tipo) {
    if (tipo[0]!='X' && tipo[0]!='Y') return omision(tipo);
    using Resumen = array<int,4>;
    map<Resumen,int> id;
    vector<Resumen> cola;
    auto insertar = [&](Resumen x) {
        auto [i,nueva] = id.emplace(x,int(id.size()));
        if (nueva) cola.push_back(x);
        return i->second;
    };
    insertar({0,0,0,0});
    Automata r;
    for (size_t i=0; i<cola.size(); ++i) {
        auto [lado,primero,ultimo,cambios]=cola[i];
        Estado u;
        u.acepta = (primero==tipo[0]-'W' && ultimo==tipo[1]-'W' &&
                    (tipo=="XX" || cambios==1));
        for (int z=1;z<=3;++z) {
            int v=lado+1; // 1 corresponde a X, 2 a Y
            u.sig[z-1]=insertar({1-lado,(!primero && z==3)?v:primero,
                z==3?v:ultimo,min(2,cambios+(z==3 && ultimo && ultimo!=v))});
        }
        r.push_back(u);
    }
    return producto(dominio({3,3,1,2,1}),minimizar(r));
}

// Una expresión usa literales, 'a' para {1,2}, '?' para {1,2,3} y
// '*uv' para cero o más repeticiones de la pareja de máscaras u,v.
static Automata expresion(const string& s) {
    AFN m;
    int ini=m.nuevo();
    m.unir(ini,4,ini);
    vector<int> actuales{ini};
    auto arco = [&](int desde,char z,int hasta) {
        exigir(z=='a'||z=='?'||(z>='1'&&z<='3'),"Símbolo de expresión no permitido");
        for (int k=1;k<=3;++k)
            if (z=='?'||(z=='a'&&k<=2)||z=='0'+k) m.unir(desde,k,hasta);
    };
    for (size_t i=0;i<s.size();++i) {
        int p=m.nuevo();
        if (s[i]=='*') {
            exigir(i+2<s.size(),"Falta una pareja de máscaras");
            int q=m.nuevo();
            for (int u:actuales) arco(u,s[i+1],p);
            arco(p,s[i+2],q);
            arco(q,s[i+1],p);
            actuales.push_back(q);
            i+=2;
        } else {
            for (int u:actuales) arco(u,s[i],p);
            actuales={p};
        }
    }
    int fin=m.nuevo();
    for (int u:actuales) m.unir(u,5,fin);
    return m.determinizar(fin);
}

int main(int argc,char** argv) try {
    ifstream f(argc>1 ? argv[1]:"perfiles.txt");
    exigir(bool(f),"No se pudo abrir el certificado");
    const vector<Clase> casos = {
        {1,0,0,0,0},{2,0,0,0,0},{3,0,3,0,0},{3,0,0,3,0},{3,0,0,0,2},
        {3,1,0,0,0},{3,2,1,1,0},{3,2,1,2,0},{3,2,2,1,0},{3,2,2,2,0},
        {3,3,2,2,1}
    };
    int total=0, cota=0;
    for (auto clase:casos) {
        Clase leida{};
        int n=0;
        for (int& v:leida) f>>v;
        f>>n;
        exigir(f && leida==clase && n>0 && n<=10000, "Falta una clase o su encabezado es incorrecto");
        auto resto=dominio(clase);
        exigir(!vacio(resto),"Clase vacía inesperada");
        int pico=int(resto.size());
        for (int j=0;j<n;++j) {
            string t; f>>t;
            exigir(bool(f) && t.size()<=27,"Perfil ausente o con más de ocho dobles reales");
            cota=max(cota,int(t.size()/3)-1);
            resto=producto(resto,perfil(t),true);
            pico=max(pico,int(resto.size()));
        }
        exigir(vacio(resto),"Quedan palabras en una clase");
        total+=n;
        for (int v:clase) cout<<v;
        cout<<"   perfiles "<<n<<"   máximo de estados "<<pico<<"   resto vacío\n";
    }
    cout<<"Primer grupo verificado. "<<casos.size()<<" clases, "<<total
        <<" entradas y una cota de "<<cota<<" dobles.\n";
    map<string,Automata> sinCubrir;
    map<string,int> cantidad;
    for (string clase:{"XX","XY","YX","A1","B1","C1","B2","C2","D2","E2","F2","G2"}) sinCubrir[clase]=orientacion(clase);
    string tipo;
    while (f>>tipo) {
        exigir(sinCubrir.count(tipo)==1,"Clase de orientación desconocida");
        string exp;
        int n=0;
        f>>exp>>n;
        exigir(f && n>0 && n<=20000,"Encabezado de subclase incorrecto");
        auto subclase=producto(orientacion(tipo),expresion(exp));
        auto resto=subclase;
        for (int j=0;j<n;++j) {
            string t; f>>t;
            exigir(bool(f) && t.size()<=36,"Perfil ausente o de más de once dobles reales");
            cota=max(cota,int(t.size()/3)-1);
            resto=producto(resto,perfil(t),true);
        }
        exigir(vacio(resto),"La expresión deja palabras sin coordinar");
        sinCubrir[tipo]=producto(sinCubrir[tipo],subclase,true);
        cantidad[tipo]+=n;
        total+=n;
    }
    exigir(f.eof(),"Error al leer el certificado");
    for (const auto& [clase,pendientes]:sinCubrir) {
        exigir(vacio(pendientes),"Cobertura incompleta de "+clase);
        cout<<clase<<"      perfiles "<<cantidad[clase]<<"   resto vacío\n";
    }
    cout<<"Total verificado de "<<total<<" entradas con a lo sumo "<<cota
        <<" dobles por perfil. Certificado parcial.\n";
    return 0;
} catch(const exception& e) {
    cerr<<"Error de verificación. "<<e.what()<<"\n";
    return 1;
}
