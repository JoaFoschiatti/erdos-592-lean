#pragma once
#include "bloques.h"
namespace nucleo {
struct FaseAlt {
    int ca, cb;
    bool derecha, pasa;
};
struct Celda {
    int kind; // En memoria 0 es fin, 1 es fija, 3 es giro. El código externo del giro es 2.
    int c = 0, d = 0, tail = 0;
    bool stop = true, g = false, p = false, q = false;
    int low = 1;
    int key() const {
        int f = (kind == 0   ? 0
                 : kind == 1 ? 1 + 4 * (c - 1)
                             : 2 + 4 * (c - 1) + 16 * (d - 1) + 64 * (low - 1) +
                                   256 * (int(stop) + 2 * g + 4 * p + 8 * q));
        return f + 4096 * tail;
    }
};
// Los programas con un mismo sufijo comparten las celdas correspondientes.
// En cada giro se reservan las dos posibles continuaciones.
struct Plano {
    vector<Celda> cells;
    vector<array<V, 4>> arcs;
    V good, bad;
    unordered_map<int, int> ids;
    vector<T> plans;
    map<string, int> ix;
    int add(Celda n) {
        assert(n.tail < (1 << 19));
        if (n.kind == 3 && n.c == 4)
            n.p = false;
        if (n.kind == 3 && n.d == 4)
            n.q = false;
        auto [it, ins] = ids.emplace(n.key(), cells.size());
        int i = it->second;
        if (!ins)
            return i;
        cells.push_back(n);
        arcs.emplace_back();
        good.push_back(0);
        bad.push_back(0);
        if (n.kind == 3) {
            int y = add({3, n.d, n.c, n.tail, !n.stop, false, n.q, false});
            int z = add({3, n.d, n.c, n.tail, !n.stop, false, n.q, n.p});
            good[i] = y;
            bad[i] = z;
        } else
            good[i] = bad[i] = n.tail;
        for (int h = 1; h <= 4; h++) {
            V dest;
            if (n.kind == 0) {
            } else if (n.kind == 1) {
                if (h == 4 || h == n.c)
                    dest = {n.tail};
            } else if (n.kind == 3 && (h == 4 || (n.g ? h == n.low : (n.low <= h && h <= n.c)))) {
                bool falta = n.p && (h < n.c);
                int r = falta ? bad[i] : good[i];
                dest = {r};
                if (n.stop && !n.q && !falta)
                    dest.push_back(n.tail);
            }
            arcs[i][h - 1] = std::move(dest);
        }
        return i;
    }
    Plano() { add({0}); }
    T form(const vector<FaseAlt> &u, int k, bool flag, int low = 1) {
        if (k == int(u.size()))
            return {add({1, 4}), add({1, 4}), 0};
        auto [a, b, r, h] = u[k];
        auto s = form(u, k + 1, h, r ? a : b);
        int act = add({3, a, b, s[1], !r, flag, (!r || h), (r || h), low});
        int dbl = add({1, r ? b : a, 0, s[2]});
        int wait = s[0];
        return {act, r ? wait : dbl, r ? dbl : wait};
    }
    static vector<FaseAlt> leer(const string &t) {
        vector<FaseAlt> u;
        int a = 0, b = 1;
        for (int i = 0; i < int(t.size()); i += 3) {
            bool flag = t[i] < 'a';
            int d = t[i] - (flag ? 'A' : 'a');
            assert(d == a || d == b);
            int c = 3 - a - b;
            int ca = t[i + 1] - '0', cb = t[i + 2] - '0';
            if (a > b)
                swap(ca, cb);
            u.push_back({ca, cb, d == b, flag});
            a = a + b - d;
            b = c;
        }
        assert(a == 1 || b == 1);
        u.push_back({4, 4, a != 1, false});
        return u;
    }
    int insertar(const string &s) {
        auto [it, n] = ix.emplace(s, plans.size());
        if (!n)
            return it->second;
        plans.push_back(form(leer(s), 0, false));
        return plans.size() - 1;
    }
    V step(const V &s, int h) const {
        V z;
        for (int q : s)
            for (int i : arcs[q][h - 1])
                z.push_back(i);
        sort(z.begin(), z.end());
        z.erase(unique(z.begin(), z.end()), z.end());
        return z;
    }
    int flags(int i) const {
        V s{i};
        int d = 0;
        for (int k = 0; k < 3; k++) {
            if (binary_search(s.begin(), s.end(), 0))
                d |= (1 << k);
            s = step(s, 4);
        }
        return d;
    }
};
// Determinización de las lecturas. Las etiquetas q, q1 y q2 se refieren
// a cero, uno y dos símbolos 4 antes del cuerpo de la palabra.
struct Letras {
    Graph &g;
    Plano &p;
    vector<V> sets;
    unordered_map<V, int, VHash> id;
    int B;
    V ord, ones, twos, remap;
    Letras(Graph &g, Plano &p) : g(g), p(p), B(g.d.size()) {}
    int add(const V &v) {
        if (v.empty())
            return 0;
        auto [it, n] = id.emplace(v, int(sets.size()));
        if (n)
            sets.push_back(v);
        return it->second + 1;
    }
    int rep(int k) const { return k == 0 ? 0 : 2 * (B + k - 1) + ((ord[k - 1] & 4) != 0); }
    int normal(int k) const { return 2 * remap[k / 2] + (k & 1); }
    int nombre(int k) const { return normal(rep(k)); }
    void make() {
        V flags;
        for (int i = 0; i < int(p.cells.size()); i++) {
            flags.push_back(p.flags(i));
            int x = add({i});
            assert(x == i + 1);
        }
        for (int i = 0; i < int(p.cells.size()); i++) {
            V s = p.step({i}, 4);
            ones.push_back(add(s));
            twos.push_back(add(p.step(s, 4)));
        }
        VT raw;

        for (size_t i = 0; i < sets.size(); i++) {
            V v = sets[i];
            int m = 0;
            for (int x : v)
                m |= flags[x];
            ord.push_back(m);
            T t;
            for (int h = 1; h <= 3; h++)
                t[h - 1] = add(p.step(v, h));
            raw.push_back(t);
            if (raw.size() > 4000000)
                throw runtime_error("Conjuntos desbordados");
        }
        for (auto t : raw) {
            for (int &q : t)
                q = rep(q) ^ int((ord[g.d.size() - B] & 4) != 0);
            g.d.push_back(t);
        }
        remap = g.reduce(B);
    }
    int q(int i) const { return nombre(i + 1); }
    int q1(int i) const { return nombre(ones.at(i)); }
    int q2(int i) const { return nombre(twos.at(i)); }
    T role(int k) const {
        T r = p.plans.at(k);
        for (int &x : r)
            x = q2(x);
        return r;
    }
};
} // namespace nucleo
