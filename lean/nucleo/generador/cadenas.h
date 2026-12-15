#pragma once
#include "colecciones.h"
namespace nucleo {
int path(int i, int n) {
    assert(0 <= i && i < n);
    if (n == 1)
        return 0;
    int k = n / 2;
    return i < k ? 2 * path(i, k) : 2 * path(i - k, n - k) + 1;
}
struct Cadenas {
    const Family &a;
    V mark;
    struct Clausula {
        V texto;
        int hoja;                     // camino en el árbol de cláusulas
        vector<pair<int, int>> links; // antecedente y signo del pivote
    };
    vector<Clausula> c;
    explicit Cadenas(const Family &f) : a(f), mark(a.var.size() * 2 + 2) {}
    void source(const Item &t, int hoja) {
        auto v = literales(t.c);
        c.push_back({std::move(v), hoja, {}});
    }
    void resolve(const Item &t) {
        int stamp = c.size() + 1;
        auto v = literales(t.c);
        for (int q : v)
            mark[q] = stamp;
        vector<pair<int, int>> used;
        for (int ref : t.refs) {
            int pivot = -1;
            for (int q : c.at(ref - 1).texto) {
                assert(mark[q ^ 1] != stamp);
                if (mark[q] != stamp) {
                    assert(pivot == -1);
                    pivot = q;
                }
            }
            used.emplace_back(ref - 1, pivot);
            if (pivot >= 0)
                mark[pivot ^ 1] = stamp;
        }
        assert(used.back().second == -1);
        reverse(used.begin(), used.end());
        c.push_back({std::move(v), -1, std::move(used)});
    }
    void create(const V &localPaths, const V &profilePaths) {
        int j = 0, k = 0, r = 0;
        for (int t : a.sequence) {
            if (t == 0) {
                source(a.loc[j], localPaths[j]);
                j++;
            }
            if (t == 1) {
                source(a.profiles[k], profilePaths[k]);
                k++;
            }
            if (t == 2)
                resolve(a.rup[r++]);
        }
        assert(c.back().texto.empty());
    }
    void save(const string &stem) {
        auto out = [](Salida &f, const V &v) {
            f.word(v.size());
            for (int x : v)
                f.word(x);
        };
        Salida d(stem + ".prueba");
        d.word(c.size());
        long long terms = 0;
        for (auto &e : c) {
            out(d, e.texto);
            d.word(e.links.size());
            if (e.links.empty()) {
                d.word(e.hoja);
                continue;
            }
            for (auto [r, q] : e.links) {
                d.word(r);
                if (q >= 0)
                    d.word(q);
            }
            terms += e.links.size() - 1;
        }
        cerr << "Inputs " << (a.loc.size() + a.profiles.size()) << " clauses " << c.size()
             << " steps " << terms << "\n";
    }
};
} // namespace nucleo
