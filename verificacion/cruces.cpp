// Búsqueda directa de lecturas con la condición de cruce en todas las operaciones.
// C++17. Sin bibliotecas externas ni ficheros auxiliares.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

struct Marca {
    int altura;  // separación con la marca anterior, 4 si es la primera
    int lado;    // 1 para el compañero menor, 2 para el mayor, 3 para ambos
};

// Una entrada de la lista es la máscara de vistas que usan esa salida.
static bool cruce(const int *lista, int n) {
    int primero[2]={n,n}, ultimo[2]={-1,-1};
    for(int i=0;i<n;++i) for(int u=0;u<2;++u) if(lista[i] & (1<<u)){
        primero[u]=min(primero[u],i);
        ultimo[u]=i;
    }
    // Primera derecha y última izquierda de los huecos interiores de cada lista.
    int fin[2]={n,n}, inicio[2]={-1,-1};
    for(int u=0;u<2;++u){
        int anterior=-1;
        for(int i=primero[1-u];i<=ultimo[1-u];++i) if(lista[i] & (1<<u)){
            if(anterior!=-1){
                fin[u]=min(fin[u],i);
                inicio[u]=anterior;
            }
            anterior=i;
        }
    }
    return fin[0]>inicio[1] && fin[1]>inicio[0];
}

struct Busqueda {
    static constexpr int capacidad=64;
    int n, niveles;
    string tira, lectura;
    array<int,3> pos{};
    vector<Marca> marca[3];

    // Se revisa el nodo que contiene la última marca. Los demás ya se revisaron.
    bool admisible(const vector<Marca> &v) const {
        for(int h=1;h<=3;++h) if(niveles & (1<<(h-1))){
            int s[capacidad], m=0, actual=0;
            // Leemos de derecha a izquierda. La condición es simétrica al invertir.
            for(auto i=v.rbegin();i!=v.rend();++i){
                actual|=i->lado;
                if(i->altura>=h){
                    s[m++]=actual;
                    actual=0;
                    if(i->altura>h) break;
                }
            }
            if(!cruce(s,m))return false;
        }
        return true;
    }
    // ¿Alcanza el máximo desde la aparición anterior en esa vista?
    bool alcanza(int a,int lado,int valor,int hueco) const {
        if(valor==4 || hueco>=valor)return true;
        for(auto it=marca[a].rbegin();it!=marca[a].rend();++it){
            if(it->lado & lado) return false;
            if(it->altura>=valor) return true;
        }
        return false;
    }

    bool buscar(int a,int b,int c){
        // Se retira C en su turno y se termina el par AB.
        if(c>=0 && a==2 && pos[1]==n && pos[2]==n){
            lectura+='!';
            if(buscar(b,c,-1))return true;
            lectura.pop_back();
            return false;
        }
        int i=a+b-1;
        if(pos[i]==n){
            if(c!=-1 || a!=1)return false;
            lectura+="!!";
            return true;
        }
        int j=(c<0 ? -1 : a+c-1);
        int p=tira[pos[i]]-'0', q=(j<0 ? 4 : tira[pos[j]]-'0');
        int hueco=min(p,q), lado=(c<0 || b<c ? 1 : 2);
        if(!marca[a].empty())hueco=min(hueco,3);
        if(!alcanza(a,lado,p,hueco))return false;
        for(int doble=1;doble>=0;--doble){
            if(doble && (j<0 || pos[j]==n || !alcanza(a,3-lado,q,hueco)))continue;
            marca[a].push_back({hueco,doble?3:lado});
            if(admisible(marca[a])){
                ++pos[i];
                if(doble) ++pos[j];
                lectura+=char((doble?'A':'a')+a);
                if(doble?buscar(b,c,a):buscar(b,a,c))return true;
                lectura.pop_back();
                --pos[i];
                if(doble) --pos[j];
            }
            marca[a].pop_back();
        }
        return false;
    }
    bool resolver(const string &w,int mascara=7){
        if(w.empty() || w.size()%2==0 || w.size()+3>=capacidad ||
           w.find_first_not_of("123")!=string::npos)throw runtime_error("Palabra no válida");
        niveles=mascara;
        tira="44"+w+"4";
        n=int(tira.size())-1;
        lectura.clear();
        pos.fill(0);
        for(auto &v:marca)v.clear();
        return buscar(0,1,2);
    }
};

// Comprobación independiente de un testigo. Reconstruye las marcas de cada
// vértice, proyecta de nuevo a los tres pares y revisa cada nodo completo.
static void validar(const string &w,const string &registro) {
    auto exigir=[](bool ok){if(!ok)throw runtime_error("Testigo incorrecto");};
    vector<int> orden={0,1,2};
    vector<Marca> v[3];
    int avance[3]={};
    const string tira="44"+w;
    for(char simbolo:registro) {
        exigir(!orden.empty());
        int a=orden.front();
        orden.erase(orden.begin());
        if(simbolo=='!'){
            exigir(a==int(orden.size()));
            for(int b:orden) exigir(avance[a+b-1]==int(tira.size()));
            continue;
        }
        exigir(!orden.empty());
        bool doble=(simbolo==char('A'+a));
        exigir((doble && orden.size()==2) || simbolo==char('a'+a));
        int lados=0;
        for(int z=0;z<=int(doble);++z){
            int b=orden[z], e=a+b-1;
            exigir(avance[e]<int(tira.size()));
            exigir(((avance[e]++%2)==0)==(a<b));
            lados|=b==min((a+1)%3,(a+2)%3)?1:2;
        }
        v[a].push_back({3,lados});
        orden.insert(orden.begin()+(doble?2:1),a);
    }
    exigir(orden.empty());
    for(int a=0;a<3;++a){
        auto &lista=v[a];
        // Cotas superiores de todos los huecos a partir de las dos vistas.
        for(int fase=0;fase<2;++fase)for(int lado:{1,2}){
            int b=lado==1?min((a+1)%3,(a+2)%3):max((a+1)%3,(a+2)%3);
            int anterior=-1, k=(a>b);
            for(int i=0;i<int(lista.size());++i)if(lista[i].lado&lado){
                if(anterior!=-1){
                    exigir(k<int(w.size()));
                    int h=w[k]-'0', mx=0;
                    for(int j=anterior+1;j<=i;++j){
                        if(!fase)lista[j].altura=min(lista[j].altura,h);
                        mx=max(mx,lista[j].altura);
                    }
                    if(fase)exigir(mx==h);
                    k+=2;
                }
                anterior=i;
            }
            exigir(k>=int(w.size()));
        }
        for(int h=1;h<=3;++h){
            vector<int> salidas;
            auto nodo=[&](){
                vector<int> p,q;
                for(int i=0;i<int(salidas.size());++i){
                    if(salidas[i]&1)p.push_back(i);
                    if(salidas[i]&2)q.push_back(i);
                }
                for(int i=1;i<int(p.size());++i)for(int j=1;j<int(q.size());++j)
                    if(q.front()<=p[i-1] && p[i]<=q.back() &&
                       p.front()<=q[j-1] && q[j]<=p.back())
                        exigir(max(p[i-1],q[j-1])<min(p[i],q[j]));
                salidas.clear();
            };
            for(auto u:lista) {
                if(u.altura>h)nodo();
                if(salidas.empty() || u.altura>=h)salidas.push_back(u.lado);
                else salidas.back()|=u.lado;
            }
            nodo();
        }
    }
}

int main(int argc,char **argv){
    Busqueda juego;
    if(argc>1){
        for(int i=1;i<argc;++i){
            if(juego.resolver(argv[i])){
                validar(argv[i],juego.lectura);
                cout<<argv[i]<<" "<<juego.lectura<<endl;
            }
            else cout<<argv[i]<<" sin testigo de cruce"<<endl;
        }
        return 0;
    }
    int total=0;
    for(int longitud=1;longitud<=11;longitud+=2){
        int cuenta=0;
        string w(longitud,'1');
        do {
            if(!juego.resolver(w)){
                cerr<<"No se encontró testigo para "<<w<<endl;
                return 1;
            }
            validar(w,juego.lectura);
            ++cuenta;
            int j=longitud-1;
            while(j>=0 && w[j]=='3')w[j--]='1';
            if(j<0)break;
            ++w[j];
        }while(true);
        total+=cuenta;
        cout<<"Longitud "<<longitud<<" con "<<cuenta<<" palabras verificadas."<<endl;
    }
    cout<<"Total de palabras verificadas = "<<total<<endl;
}
