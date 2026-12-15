#pragma once
// Se reutilizan los tipos de autómatas y los lectores externos para proponer
// datos al verificador. Sus funciones main no se ejecutan.
#define main erdos592_main_factores
#include "factores.cpp"
#undef main
#define main erdos592_main_perfiles
#include "cobertura.cpp"
#undef main
#include <cassert>
#include <unordered_set>
#include <tuple>
#include <numeric>
#include <ctime>
#include <cstring>
#include <deque>
using V = vector<int>;
using A = Automata;
using T = array<int, 3>;
using U = uint64_t;
using VT = vector<T>;

struct VHash {
    template <class C> size_t operator()(const C &x) const {
        U h = 0xcbf29ce484222325ULL;
        for (auto y : x)
            h = (h ^ uint32_t(y)) * 0x100000001b3ULL;
        h ^= h >> 29;
        return h;
    }
};
struct Graph {
    // La etiqueta 2*i+a acepta la palabra vacía si a=1.
    // Los estados complementarios comparten fila. Se cambia la polaridad al leer.
    VT d{{0, 0, 0}};
    unordered_map<V, int, VHash> memo;
    V canonical(const A &a) const {
        V id(a.size(), -1);
        V q{0}, key;
        id[0] = 0;
        for (size_t j = 0; j < q.size(); j++) {
            auto &e = a[q[j]];
            for (int t : e.sig) {
                if (id[t] < 0) {
                    id[t] = int(q.size());
                    q.push_back(t);
                }
                key.push_back(2 * id[t] + (a[t].acepta ^ e.acepta));
            }
        }
        return key;
    }
    int insert(const A &a) {
        V key = canonical(a);
        int base = d.size();
        auto [it, ok] = memo.emplace(key, base);
        if (ok) {

            for (size_t i = 0; i < key.size(); i += 3)
                d.push_back({2 * base + key[i], 2 * base + key[i + 1], 2 * base + key[i + 2]});
        }
        return 2 * it->second + a[0].acepta;
    }
    int next(int q, int l) const { return d[q >> 1][l] ^ (q & 1); }
    A fetch(int q) const {
        unordered_map<int, int> mp;
        V z;
        auto put = [&](int j) {
            auto [it, ins] = mp.emplace(j, mp.size());
            if (ins)
                z.push_back(j);
            return it->second;
        };
        put(q);
        A a;
        for (size_t i = 0; i < z.size(); i++) {
            int v = z[i];
            Estado e;
            e.acepta = v & 1;
            for (int k = 0; k < 3; k++)
                e.sig[k] = put(next(v, k));
            a.push_back(e);
        }
        return a;
    }
    // Refinamiento hasta la igualdad de firmas. Los primeros estados
    // forman un subgrafo cuya numeración se conserva.
    V reduce(int already = 1) {
        memo.clear();
        memo.rehash(0);
        int n = d.size();
        V curr(n), follow(n), link(n);
        int h = 2;
        while (h < n * 2)
            h *= 2;
        V start(h, -1);
        int k = 1;
        VT z(n);
        for (;;) {
            fill(start.begin(), start.end(), -1);
            int m = 0;
            for (int i = 0; i < n; i++) {
                T t;
                for (int j = 0; j < 3; j++)
                    t[j] = 2 * curr[d[i][j] / 2] + (d[i][j] & 1);
                int b = VHash{}(t) & (h - 1);
                int l = start[b];
                for (; l >= 0; l = link[l])
                    if (z[l] == t)
                        break;
                if (l < 0) {
                    l = m++;
                    z[l] = t;
                    link[l] = start[b];
                    start[b] = l;
                }
                follow[i] = l;
            }
            curr.swap(follow);
            if (k == m) {
                d.assign(z.begin(), z.begin() + k);
                break;
            }
            k = m;
        }
        for (int i = 0; i < already; i++)
            assert(curr[i] == i);
        return curr;
    }
};
struct Item {
    string op;
    V c, refs;
};
struct Family {
    string name;
    V base;
    vector<pair<int, int>> var{{0, 0}};
    vector<Item> loc, profiles, rup;
    V sequence;
    void load(Graph &g, istream &f) {
        int l;
        string t, m, s, u;
        f >> l >> t >> m;
        Caso z(l, t, m);
        name = z.nombre;
        for (auto &x : z.base)
            base.push_back(g.insert(x));
        getline(f, s);
        while (getline(f, s) && s != "fin") {
            istringstream in(s);
            in >> u;
            if (u == "@") {
                z.definicion(in);
                auto it = z.pred.find(var.size());
                assert(it != z.pred.end());
                var.emplace_back(it->second.columna, g.insert(it->second.lenguaje));
                continue;
            }
            if (u == "r") {
                rup.push_back({u, hastaCero(in), hastaCero(in)});
                sequence.push_back(2);
                continue;
            }
            if (u == "+") {
                loc.push_back({u, resto(in), {}});
                sequence.push_back(0);
                continue;
            }
            profiles.push_back({u, resto(in), {}});
            sequence.push_back(1);
        }
    }
    void remap(const V &map) {
        for (int &q : base)
            q = 2 * map[q / 2] + (q & 1);
        for (auto &[i, q] : var)
            q = 2 * map[q / 2] + (q & 1);
    }
};
