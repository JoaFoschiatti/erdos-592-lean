#pragma once
// Verificador autónomo para el criterio de las tres lecturas. C++17.
// Las palabras de entrada usan las letras 1, 2, 3. El 4 marca los dos
// comienzos libres y el 5 es una terminación que no se puede anticipar.
// No se hacen pruebas probabilísticas ni se impone una longitud máxima.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

static void exigir(bool p, const string& mensaje) {
    if (!p) throw runtime_error(mensaje);
}

struct Estado {
    array<int, 3> sig{};
    bool acepta = false;
};

using Automata = vector<Estado>; // inicial 0, completo

// Refinamiento de la partición por lenguajes residuales. Dos estados
// separados alguna vez siguen separados en todas las rondas posteriores.
static Automata minimizar(const Automata& a) {
    const int n = int(a.size());
    vector<int> clase(n), nueva(n), enlace(n);
    int tam = 1;
    while (tam < 2 * n) tam *= 2;
    vector<int> inicio(tam);
    for (int i = 0; i < n; ++i) clase[i] = a[i].acepta;
    int previo = -1;
    while (true) {
        fill(inicio.begin(), inicio.end(), -1);
        int cantidad = 0;
        for (int i = 0; i < n; ++i) {
            uint64_t llave = a[i].acepta;
            for (int s : a[i].sig) llave = llave * 1000003 + clase[s];
            int b = int((llave ^ (llave >> 19)) & (tam-1));
            int j = inicio[b];
            for (; j >= 0; j = enlace[j]) {
                if (a[i].acepta != a[j].acepta) continue;
                int k = 0;
                while (k < 3 && clase[a[i].sig[k]] == clase[a[j].sig[k]]) ++k;
                if (k == 3) break; // igualdad exacta, incluso si hubo colisión
            }
            if (j < 0) {
                nueva[i] = cantidad++;
                enlace[i] = inicio[b];
                inicio[b] = i;
            } else nueva[i] = nueva[j];
        }
        clase.swap(nueva);
        if (cantidad == previo) break;
        previo = cantidad;
    }
    Automata r(previo);
    for (int i = 0; i < n; ++i) {
        auto& e = r[clase[i]];
        e.acepta = a[i].acepta;
        for (int j = 0; j < 3; ++j) e.sig[j] = clase[a[i].sig[j]];
    }
    return r;
}

// Construye los estados alcanzables de A intersección B o de A menos B.
static Automata producto(const Automata& a, const Automata& b, bool restar = false) {
    const int n = int(b.size());
    vector<int> id(a.size() * b.size(), -1);
    vector<size_t> cola;
    auto insertar = [&](int i, int j) {
        size_t clave = size_t(i)*n + j;
        if (id[clave] < 0) {
            id[clave] = int(cola.size());
            cola.push_back(clave);
        }
        return id[clave];
    };
    insertar(0, 0);
    Automata r;
    for (size_t t = 0; t < cola.size(); ++t) {
        const auto& u = a[cola[t]/n];
        const auto& v = b[cola[t]%n];
        Estado e;
        e.acepta = u.acepta && (v.acepta != restar);
        for (int j = 0; j < 3; ++j) e.sig[j] = insertar(u.sig[j], v.sig[j]);
        r.push_back(e);
    }
    return minimizar(r);
}

static bool vacio(const Automata& a) {
    return none_of(a.begin(), a.end(), [](const Estado& s){return s.acepta;});
}

// Clases de palabras impares. Los primeros cuatro parámetros son el
// máximo de X, el máximo de Y, la primera y la última letra de X.
// En estos campos 0 significa sin condición. En el quinto campo 0 es
// libre, 1 prohíbe el factor 33 y 2 lo exige.
using Clase = array<int, 5>;
[[maybe_unused]] static Automata dominio(const Clase& f) {
    using Resumen = array<int, 6>;
    vector<Resumen> cola;
    map<Resumen, int> id;
    auto insertar = [&](Resumen u) {
        auto [p, nuevo] = id.emplace(u, int(id.size()));
        if (nuevo) cola.push_back(u);
        return p->second;
    };
    insertar({0,0,0,0,0,0});
    Automata r;
    for (size_t i = 0; i < cola.size(); ++i) {
        auto [paridad,x,y,inicial,ultima,ady] = cola[i];
        Estado e;
        e.acepta = paridad && (!f[0] || x == f[0]) && (!f[1] || y == f[1])
            && (!f[2] || inicial == f[2]) && (!f[3] || ultima == f[3])
            && (!f[4] || ady == f[4]-1);
        for (int l = 1; l <= 3; ++l) {
            e.sig[l-1] = insertar({1-paridad,paridad ? x : max(x,l),
                paridad ? max(y,l) : y, inicial ? inicial : l,l,
                ady || (ultima == 3 && l == 3)});
        }
        r.push_back(e);
    }
    return minimizar(r);
}

// Autómata no determinista, con hasta 128 estados para los certificados
// concretos. Si hay más, se rechaza el certificado. No se trunca.
struct AFN {
    using Conjunto = array<uint64_t,2>;
    vector<array<Conjunto, 6>> aristas;
    int nuevo() {
        exigir(aristas.size() < 128, "Certificado demasiado grande para el verificador");
        aristas.emplace_back();
        return int(aristas.size())-1;
    }
    void unir(int a,int x,int b) { aristas.at(a).at(x)[b/64] |= uint64_t(1)<<(b%64); }
    Conjunto leer(Conjunto s,int x) const {
        Conjunto r{};
        for (int j = 0; j < int(aristas.size()); ++j) if ((s[j/64]>>(j%64))&1) {
            for (int k = 0; k < 2; ++k) r[k] |= aristas[j][x][k];
        }
        return r;
    }
    Automata determinizar(int final) const {
        vector<Conjunto> cola;
        map<Conjunto,int> id;
        auto insertar = [&](Conjunto s) {
            auto [p,nuevo] = id.emplace(s,int(id.size()));
            if (nuevo) cola.push_back(s);
            return p->second;
        };
        insertar(leer(leer({1,0},4),4));
        Automata r;
        for (size_t i = 0; i < cola.size(); ++i) {
            Conjunto s = cola[i], fin = leer(s,5);
            Estado e;
            e.acepta = (fin[final/64]>>(final%64))&1;
            for (int x = 1; x <= 3; ++x) e.sig[x-1] = insertar(leer(s,x));
            r.push_back(e);
        }
        return minimizar(r);
    }
};

// Una fase por cada terna del texto. 'a', 'b', 'c' identifican a quien
// emite la doble. Mayúscula indica que la otra vista ha cubierto ya la
// separación del primer turno siguiente. Los dígitos son las cotas
// en orden alfabético de los dos vértices activos al comenzar la fase.
static Automata lectura(const string& texto,int par) {
    exigir(!texto.empty() && texto.size()%3 == 0, "Longitud de perfil inválida");
    AFN m;
    int entrada = m.nuevo();
    int a=0,b=1,c=2, anterior=1;
    bool cubierto=false;
    for (size_t i=0; i<texto.size(); i+=3) {
        bool fin = i+3==texto.size();
        char nombre = texto[i];
        bool pasa = 'A'<=nombre && nombre<='C';
        int d = nombre - (pasa ? 'A' : 'a');
        exigir(d==a || d==b, "Doble fuera del par activo");
        exigir(!fin || (d==2 && !pasa), "La última doble debe cerrar C");
        int otro=a+b-d;
        int cota[3]={0,0,0};
        cota[min(a,b)]=texto[i+1]-'0';
        cota[max(a,b)]=texto[i+2]-'0';
        for (int z : {a,b}) exigir(cota[z]>=1 && cota[z]<=4, "Cota inválida");

        // El par se identifica por la suma de los códigos de sus vértices.
        // AB = 1, AC = 2, BC = 3.
        if (par==a+b) {
            int salida=m.nuevo();
            int estado[2][4]; // turno y máscara de máximos ya alcanzados
            for (auto& fila:estado) for (int& q:fila) q=m.nuevo();
            int necesarios = (cota[d]<4 ? 1:0) | ((pasa && cota[otro]<4) ? 2:0);
            for (int s=-1; s<8; ++s) {
                bool inicio=s<0;
                int turno=inicio ? 0:s/4;
                int actor=turno ? b:a;
                int origen=inicio ? entrada:estado[turno][s%4];
                for (int l=1;l<=5;++l) {
                    if (l==5 && (!fin || actor!=d)) continue;
                    int r=min(4,l);
                    if (inicio && r<anterior) continue;
                    if (inicio && cubierto && r!=4 && r!=anterior) continue;
                    if (r!=4 && r>cota[actor] && !(inicio && cubierto)) continue;
                    int mask=inicio ? 0:s%4;
                    if (r>=cota[actor]) mask |= (actor==d ? 1:2);
                    if (l<5) m.unir(origen,l,estado[1-turno][mask]);
                    if (actor==d && (l==5)==fin && (mask&necesarios)==necesarios)
                        m.unir(origen,l,salida);
                }
            }
            entrada=salida;
        } else if (par==c+d) {
            int destino=m.nuevo();
            if (fin) m.unir(entrada,5,destino);
            else for (int l=1;l<=4;++l)
                if (l==4 || l==cota[d]) m.unir(entrada,l,destino);
            entrada=destino;
        } else if (fin) {
            // AB, ya sin C. Solo su primer símbolo pendiente pudo haber
            // impuesto una cota a los movimientos de la última fase.
            int cola=m.nuevo(), destino=m.nuevo();
            for (int l=1;l<=4;++l) {
                if (l>=cota[otro]) m.unir(entrada,l,cola);
                m.unir(cola,l,cola);
            }
            m.unir(entrada,5,destino);
            m.unir(cola,5,destino);
            entrada=destino;
        }
        a=otro; b=c; c=d;
        anterior=cota[otro]; cubierto=pasa;
    }
    return m.determinizar(entrada);
}

[[maybe_unused]] static Automata perfil(const string& t) {
    return producto(producto(lectura(t,1),lectura(t,2)),lectura(t,3));
}

