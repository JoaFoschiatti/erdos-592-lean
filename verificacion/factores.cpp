// Verificación de certificados por factores independientes del tipo de palabra.
// Cada fila de la deducción se comprueba sin invocar un solucionador SAT.
#include "automatas.hpp"
#include <sstream>
#include <set>

using Lista = vector<int>;

static int entero(istream &in) {
    int k;
    exigir(bool(in >> k) && k > -100000000 && k < 100000000, "Se esperaba un entero");
    return k;
}

static Lista resto(istream &in) {
    Lista s;
    in >> ws;
    while (!in.eof()) {
        int a=entero(in);
        exigir(a!=0,"Literal nulo en una cláusula");
        s.push_back(a);
        in >> ws;
    }
    return s;
}

static Lista hastaCero(istream &in) {
    Lista r;
    for (int a=entero(in); a; a=entero(in)) r.push_back(a);
    return r;
}

static void finDeFila(istream &in) {
    in >> ws;
    exigir(in.eof(),"Texto inesperado al final de una fila");
}

// El tramo comienza en paridad p y termina justo antes de la paridad q.
// El primer y el último símbolo están en {1,2}. Los valores f y l son las
// restricciones adicionales en los extremos, o cero. Los bits 1 y 2 de m
// permiten treses en posiciones de X e Y respectivamente. Se prohíbe 33.
static Automata tramo(int p,int q,int f,int l,int m) {
    Automata d(9); // dos paridades por cuatro posibles letras previas, más pozo
    auto indice=[&](int lado,int anterior){return 4*(lado^p)+anterior;};
    for (int lado:{0,1}) for (int a=0;a<=3;++a) {
        Estado &e=d[indice(lado,a)];
        e.acepta=lado==q && a>0 && a<3 && (!l || a==l);
        for (int z=1;z<=3;++z) {
            const bool ok= !((a==0 && f && z!=f) ||
                (z==3 && (!a || a==3 || !(m & (1 << lado)))));
            e.sig[z-1]=ok ? indice(1-lado,z) : 8;
        }
    }
    d[8].sig.fill(8);
    return minimizar(d);
}

// Estados en los que se puede terminar en el primer autómata leyendo una
// palabra del segundo, desde cualquiera de los estados de la lista.
static Lista destinos(const Automata &a,Lista inicios,const Automata &b) {
    const int n=int(b.size());
    vector<bool> visto(a.size()*n), final(a.size());
    Lista cola, resultado;
    auto agregar=[&](int i,int j) {
        int par=i*n+j;
        if (!visto[par]) cola.push_back(par);
        visto[par]=true;
    };
    for (int t:inicios) agregar(t,0);
    for (size_t i=0;i<cola.size();++i) {
        int p=cola[i]/n,q=cola[i]%n;
        if (b[q].acepta) final[p]=true;
        for (int x=0;x<3;++x) agregar(a[p].sig[x],b[q].sig[x]);
    }
    for (int i=0;i<int(a.size());++i) if (final[i]) resultado.push_back(i);
    return resultado;
}

// Un perfil precedido de ~ se ensaya en la palabra reflejada. Se parte
// de todos los estados no finales y se leen las transiciones al revés.
// Así se detecta si alguna elección de los tramos da un rechazo.
static Lista retroceder(const Automata &a, const Lista &inicio, const Automata &b) {
    vector<array<Lista,3>> pre(a.size());
    for (int i=0;i<int(a.size());++i) for (int l=0;l<3;++l)
        pre[a[i].sig[l]][l].push_back(i);
    int n=int(b.size());
    vector<bool> vistos(a.size()*n), fin(a.size());
    Lista cola, resultado;
    auto agregar=[&](int x,int y) {
        int t=x*n+y;
        if (!vistos[t]) cola.push_back(t);
        vistos[t]=true;
    };
    for (int s:inicio) agregar(s,0);
    for (size_t i=0;i<cola.size();++i) {
        int x=cola[i]/n, y=cola[i]%n;
        if (b[y].acepta) fin[x]=true;
        for (int l=0;l<3;++l) for (int z:pre[x][l]) agregar(z,b[y].sig[l]);
    }
    for (int j=0;j<int(a.size());++j) if (fin[j]) resultado.push_back(j);
    return resultado;
}

struct Predicado { int columna; Automata lenguaje; };

struct Caso {
    string nombre;
    vector<Automata> base;
    map<int,Predicado> pred;
    vector<Lista> clausulas{{}};  // se numera desde uno
    int reglas=0, locales=0, pasos=0, maxDobles=0;
    Caso(int final,const string &tipos,const string &permisos) {
        exigir((final==1 || final==2) && !tipos.empty() &&
            tipos.find_first_not_of("01")==string::npos &&
            permisos.size()==tipos.size()+1 &&
            permisos.find_first_not_of("0123")==string::npos, "Cabecera incorrecta");
        nombre=to_string(final)+" "+tipos+" "+permisos;
        for (size_t j=0;j<permisos.size();++j) {
            int p=j?1-(tipos[j-1]-'0'):0;
            int q=j<tipos.size()?tipos[j]-'0':1;
            base.push_back(tramo(p,q,j?0:1,j==tipos.size()?final:0,permisos[j]-'0'));
            exigir(!vacio(base.back()),"Dominio vacío");
        }
    }
    const Predicado &obtener(int l) const {
        auto it=pred.find(abs(l));
        exigir(it!=pred.end(),"Se usó un predicado no definido");
        return it->second;
    }
    void definicion(istream &in) {
        int col=entero(in), id=entero(in), n=entero(in);
        exigir(col>=0 && col<int(base.size()) && id>0 && !pred.count(id) &&
            0<n && n<=10000, "Predicado inválido");
        Automata a(n);
        for (Estado &s:a) {
            int t=entero(in);
            exigir(t==0 || t==1,"Indicador final incorrecto");
            s.acepta=t;
            for (int &k:s.sig) {
                k=entero(in);
                exigir(k>=0 && k<n,"Destino inexistente");
            }
        }
        finDeFila(in);
        pred.emplace(id,Predicado{col,producto(base[col],a)});
    }

    void local(istream &in) {
        Lista v=resto(in);
        exigir(!v.empty(),"Cláusula local vacía");
        int k=obtener(v[0]).columna;
        auto r=base[k];
        // Restan las palabras que hacen falsos los literales ya visitados.
        for (int l:v) {
            auto &z=obtener(l);
            exigir(z.columna==k,"Los literales locales son de columnas diferentes");
            r=producto(r,z.lenguaje,l>0);
        }
        exigir(vacio(r),"Una cláusula local no cubre todo el tramo");
        clausulas.push_back(v);
        ++locales;
    }

    void regla(const string &perfilLeido,istream &in) {
        bool reflejo=perfilLeido[0]=='~';
        string texto=reflejo ? perfilLeido.substr(1) : perfilLeido;
        Lista v=resto(in);
        auto r=base;
        for (int l:v) {
            exigir(l<0,"Una regla de perfil solo admite negaciones");
            auto &z=obtener(l);
            r[z.columna]=producto(r[z.columna],z.lenguaje);
        }
        // Por cada una de las tres lecturas se comprueba que TODAS las
        // combinaciones de los tramos acepten el perfil indicado.
        for (int par:{1,2,3}) {
            auto a=lectura(texto,par);
            if (reflejo) {
                Lista s;
                for (int i=0;i<int(a.size());++i) if (!a[i].acepta) s.push_back(i);
                for (size_t j=0;j<r.size();++j) {
                    s=retroceder(a,s,r[j]);
                    if (j+1<r.size()) {
                        Lista t;
                        for (int i=0;i<int(a.size());++i)
                            if (find(s.begin(),s.end(),a[i].sig[2])!=s.end()) t.push_back(i);
                        s=std::move(t);
                    }
                }
                exigir(find(s.begin(),s.end(),0)==s.end(),"Fallo del perfil reflejado");
                continue;
            }
            Lista s={0};
            for (size_t j=0;j<r.size();++j) {
                s=destinos(a,s,r[j]);
                if (j+1<r.size()) for(int &i:s) i=a[i].sig[2];
            }
            for (int i:s) exigir(a[i].acepta,"Un perfil no cubre el producto indicado");
        }
        maxDobles=max(maxDobles,int(texto.size()/3)-1);
        clausulas.push_back(v);
        ++reglas;
    }

    void deducir(istream &in) {
        Lista conclusion=hastaCero(in), prueba=hastaCero(in);
        finDeFila(in);
        // Suponemos falsos todos los literales de la conclusión. Cada
        // antecedente citado debe ser unitario o producir la contradicción.
        map<int,int> valor;
        for (int x:conclusion) {
            obtener(x);
            exigir(!valor.count(abs(x)),"Literal repetido en la conclusión");
            valor[abs(x)]=x>0?-1:1;
        }
        bool conflicto=false;
        for (int j:prueba) {
            exigir(j>0 && j<int(clausulas.size()) && !conflicto,"Referencia inválida");
            int libre=0;
            for (int l:clausulas[j]) {
                int dato=valor[abs(l)]*(l>0?1:-1);
                exigir(dato<=0,"Antecedente ya verdadero");
                if (!dato) {
                    exigir(libre==0,"El antecedente no es unitario");
                    libre=l;
                }
            }
            if (!libre) conflicto=true;
            else valor[abs(libre)]=libre>0?1:-1;
        }
        exigir(conflicto,"No se llegó a una contradicción");
        clausulas.push_back(conclusion);
        ++pasos;
    }

    void verificar(istream &archivo,int &numero) {
        string linea,op;
        while (getline(archivo,linea)) {
            ++numero;
            istringstream fila(linea);
            exigir(bool(fila>>op),"Fila vacía");
            if (op=="fin") {
                finDeFila(fila);
                exigir(clausulas.size()>1 && clausulas.back().empty(),"Falta la refutación");
                cout << "Caso " << nombre << " con " << reglas << " perfiles, "
                     << locales << " cláusulas locales, " << pasos << " deducciones y "
                     << maxDobles << " dobles como máximo." << endl;
                return;
            }
            if (op=="@") definicion(fila);
            else if (op=="+") local(fila);
            else if (op=="r") deducir(fila);
            else regla(op,fila);
        }
        throw runtime_error("Caso sin terminar");
    }
};

// El autómata binario lee solo la procedencia de cada 3. El bit i de
// una máscara indica que ya se han distinguido i de los treses pedidos.
struct Cabecera {
    string tipos, permisos;

    unsigned avanzar(unsigned estado,int z) const {
        unsigned nuevo=0;
        for (size_t i=0;i<=tipos.size();++i) if (estado & (1u<<i)) {
            if ((permisos[i]-'0') & (1<<z)) nuevo |= 1u<<i;
            if (i<tipos.size() && tipos[i]-'0'==z) nuevo |= 1u<<(i+1);
        }
        return nuevo;
    }
};

static bool agotar(int ultimo,vector<Cabecera> casos) {
    if (ultimo==1) {
        // Al reflejar una palabra de longitud impar no cambia la paridad
        // de las posiciones. Se invierten ambas listas de datos.
        auto original=casos;
        for (auto a:original) {
            reverse(a.tipos.begin(),a.tipos.end());
            reverse(a.permisos.begin(),a.permisos.end());
            casos.push_back(a);
        }
    } else {
        // Tres familias demostradas por cobertura.cpp para extremos (1,2).
        casos.push_back({"00","030"}); // XX
        casos.push_back({"01","102"}); // XY
        casos.push_back({"10","201"}); // YX
    }
    using Clave = pair<unsigned,vector<unsigned>>;
    vector<Clave> cola;
    vector<string> camino;
    set<Clave> vistos;
    auto insertar=[&](Clave s,const string &w) {
        if (vistos.insert(s).second) {
            cola.push_back(s);
            camino.push_back(w);
        }
    };
    insertar({0,vector<unsigned>(casos.size(),1)},"");
    int resto=0;
    for (size_t i=0;i<cola.size();++i) {
        auto [vistosXY,s]=cola[i];
        if (vistosXY==3) {
            bool cubierto=false;
            for (size_t j=0;j<casos.size();++j)
                if (s[j] & (1u<<casos[j].tipos.size())) cubierto=true;
            if (!cubierto) {
                if (resto<3) cout<<"Falta la procedencia "<<camino[i]
                    <<" para extremos (1,"<<ultimo<<").\n";
                ++resto;
            }
        }
        for (int l=0;l<2;++l) {
            auto t=s;
            for (size_t j=0;j<casos.size();++j) t[j]=casos[j].avanzar(s[j],l);
            insertar({vistosXY | (1u<<l),t},camino[i]+char('X'+l));
        }
    }
    cout<<"Extremos (1,"<<ultimo<<"), "<<cola.size()<<" estados, "<<resto
        <<" estados sin cobertura.\n";
    return !resto;
}

int main(int argc,char **argv) {
    int numero=0;
    try {
        exigir(argc>=2,"Uso: factores archivo [otros_archivos]");
        set<string> vistos;
        vector<Cabecera> familias[3];
        int numeroPerfiles=0,cota=0;
        for (int j=1;j<argc;++j) {
            ifstream archivo(argv[j]);
            exigir(bool(archivo),"No se pudo abrir el fichero");
            string linea,op,tipos,permisos;
            numero=0;
            while (getline(archivo,linea)) {
                ++numero;
                istringstream f(linea);
                exigir(bool(f>>op) && op=="caso","Se esperaba la cabecera de un caso");
                int fin=entero(f);
                exigir(bool(f>>tipos>>permisos),"Faltan parámetros de un caso");
                finDeFila(f);
                Caso caso(fin,tipos,permisos);
                exigir(vistos.insert(caso.nombre).second,"Caso repetido");
                caso.verificar(archivo,numero);
                exigir(tipos.size()<=30,"Demasiadas posiciones distinguidas");
                familias[fin].push_back({tipos,permisos});
                numeroPerfiles+=caso.reglas;
                cota=max(cota,caso.maxDobles);
            }
            exigir(archivo.eof() && numero,"Error de lectura");
        }
        cout<<"Se verificaron "<<vistos.size()<<" casos, "<<numeroPerfiles
            <<" perfiles y un máximo de "<<cota<<" dobles."<<endl;
        bool x=agotar(1,familias[1]), y=agotar(2,familias[2]);
        if (x && y)
            cout<<"Cobertura completa en combinación con los casos de cobertura.cpp."<<endl;
        else cout<<"Cobertura parcial."<<endl;
        return 0;
    } catch(const exception &e) {
        cerr<<"Error en la línea "<<numero<<" ("<<e.what()<<")."<<endl;
        return 1;
    }
}
