// Cota inferior independiente para el lema de coordinación.
// Se enumeran los registros físicos por sus acciones, sin usar la lista
// de perfiles ni el orden de turnos del algoritmo de marcas.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

constexpr int izquierda[3] = {0,0,1};
constexpr int derecha[3]   = {1,2,2};
using Indices = array<int,3>;

// Una celda por los tres números de tramos abiertos. También se guarda
// el último actor global y qué tramos ya han alcanzado su máximo.
// El actor 3 solo se usa antes de la primera acción.
struct Celda {
    static constexpr uint16_t infinito = numeric_limits<uint16_t>::max();
    array<array<uint16_t,8>,4> coste;
    Celda() { for (auto& fila: coste) fila.fill(infinito); }
};

struct Resultado {
    int minimo;
    uint64_t visitados;
};

static Resultado calcular(const string& w) {
    if (w.empty() || w.size()%2 == 0 || w.find_first_not_of("123")!=string::npos)
        throw runtime_error("Se requiere una palabra impar sobre 1, 2 y 3");
    if (w.size()>155)
        throw runtime_error("Palabra demasiado larga para esta tabla de comprobación");
    const string cinta = "44" + w + "44";
    const int n = int(cinta.size());
    const size_t base = n+1;
    vector<Celda> tabla(base*base*base);
    auto indice = [base](const Indices& i) {
        return (i[0]*base+i[1])*base+i[2];
    };
    tabla[0].coste[3][0]=0;
    uint64_t visitados=0;
    for (int a=0; a<=n; ++a) for (int b=0; b<=n; ++b) for (int c=0; c<=n; ++c) {
        Indices i{a,b,c};
        auto& casilla=tabla[indice(i)];
        for (int anterior=0; anterior<=3; ++anterior) for (int h=0; h<8; ++h) {
            const int coste=casilla.coste[anterior][h];
            if (coste==Celda::infinito) continue;
            ++visitados;
            // Se prueban las dos identidades distintas de la anterior
            // y las tres alturas de la acción nueva.
            for (int v=0; v<3; ++v) if (v!=anterior) for (int x=1; x<=3; ++x) {
                Indices destino=i;
                int alturas=h, nuevos=0;
                bool posible=true;
                for (int p=0; p<3; ++p) {
                    if (v!=izquierda[p] && v!=derecha[p]) continue;
                    const int bit=1<<p;
                    const int ultimo=i[p]%2 ? izquierda[p] : derecha[p];
                    if (i[p]==0 || ultimo!=v) {
                        // Se abre un tramo. El previo, si existe, debe
                        // haber alcanzado su altura exigida.
                        if (i[p]==n || (i[p]==0 && v!=izquierda[p])
                              || (i[p]!=0 && !(h&bit))) { posible=false; break; }
                        ++destino[p];
                        ++nuevos;
                        alturas &= ~bit;
                    }
                    const int tope=cinta[destino[p]-1]-'0';
                    if (x>tope) { posible=false; break; }
                    if (x==tope || tope==4) alturas |= bit;
                }
                if (!posible) continue;
                if (nuevos<1 || nuevos>2) throw runtime_error("Transición sin avance");
                auto& siguiente=tabla[indice(destino)].coste[v][alturas];
                // La suma de «nuevos» al terminar es tres veces n.
                siguiente=min<int>(siguiente,coste+nuevos-1);
            }
        }
    }
    int fin=Celda::infinito;
    for (int v=0; v<3; ++v) fin=min<int>(fin,tabla.back().coste[v][7]);
    // Las tres terminaciones no cuentan como marcas dobles reales.
    return {fin==Celda::infinito ? -1 : fin-3,visitados};
}

int main(int argc,char** argv) try {
    if (argc>2) throw runtime_error("Uso: minimo [palabra-intercalada]");
    const string control="121221122121121211131112111221111211221121113121311121121211311131112112111121112112111211131211131112112121121113121113112123111211131121211";
    const auto r=calcular(argc==1 ? control : argv[1]);
    cout<<"Estados alcanzables por acciones físicas = "<<r.visitados<<"\n";
    if (r.minimo<0) cout<<"No existe registro físico.\n";
    else cout<<"Mínimo de dobles reales = "<<r.minimo<<"\n";
    if (argc==1 && r.minimo!=15) throw runtime_error("La cota esperada es 15");
} catch(const exception& e) {
    cerr<<e.what()<<'\n';
    return 1;
}
