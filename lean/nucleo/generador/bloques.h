#pragma once
#include "pool.h"
#include "red.h"
using red::Bits;
using red::Ruta;
using red::Salida;

namespace nucleo {
const int WIDTH = 28;
// Logaritmos del número de filas por caso.
const int dim[20] = {16, 14, 16, 17, 16, 17, 16, 17, 17, 16,
                     17, 16, 14, 14, 15, 16, 16, 16, 16, 16};
Bits pack(const V &a, int w) {
    int n = a.size();
    Bits b((n * w + 63) / 64);
    for (int i = 0; i < n; i++) {
        unsigned v = a[i];
        assert(w == 32 || (w > 0 && w < 32 && v < (1u << w)));
        for (int j = 0; v; ++j, v >>= 1)
            if (v & 1)
                b[(i + n * j) / 64] |= U(1) << ((i + n * j) % 64);
    }
    return b;
}
Bits packT(const VT &t, int w) {
    int n = t.size();
    Bits r((3 * n * w + 63) / 64);
    for (int i = 0; i < n; i++)
        for (int k = 0; k < 3; k++) {
            unsigned v = t[i][k];
            assert(v < (1u << w));
            for (int j = k * w; v; j++, v >>= 1)
                if (v & 1)
                    r[(i + n * j) / 64] |= U(1) << ((i + n * j) % 64);
        }
    return r;
}
Bits primeros(int n) {
    Bits r((n + 63) / 64, U(-1));
    if (n % 64)
        r.back() = (U(1) << (n % 64)) - 1;
    return r;
}
Bits serie(const V &a, int n = -1) {
    if (n < 0)
        n = a.size();
    assert(n <= int(a.size()));
    Bits u((n + 1) / 2);
    for (int i = 0; i < n; i++)
        u[i / 2] |= U(uint32_t(a[i])) << (32 * (i % 2));
    return u;
}
void putroute(Salida &f, const V &p, int w) {
    Ruta r(p.size());
    r.make(p);
    f.word(red::log2up(w));
    f.ruta(r);
}
struct Modulo {
    int m, N, w, B;
    vector<Bits> banks;
    string stem;
    Modulo(int m_, string s, const Graph &g, int w_ = WIDTH)
        : m(m_), N(1 << m_), w(w_), B(g.d.size()), stem(s) {
        assert(N > B);
        auto v = g.d;
        v.resize(N);
        banks.push_back(packT(v, w));
    }
    void save() {
        Salida f(stem + ".mundo");
        f.word(m);
        f.word(w);
        f.word(banks.size());
        for (auto &t : banks)
            f.raw(t);
    }
};
// Una cláusula se descompone en disyunciones de tres predicados.
// Los estados auxiliares codifican las uniones parciales.
struct Locales {
    Graph &g;
    Modulo &mo;
    vector<V> loc;
    unordered_map<U, int> cache;
    vector<VT> root;
    Locales(Graph &g, Modulo &m) : g(g), mo(m) {}
    int unite(int x, int y) {
        if (x > y)
            swap(x, y);
        if (x == 0 || x == y)
            return y;
        if (x == 1 || (x ^ y) == 1)
            return 1;
        U t = U(x) << 32 | y;
        if (auto it = cache.find(t); it != cache.end())
            return it->second;
        auto p = producto(g.fetch(x ^ 1), g.fetch(y ^ 1));
        int z = g.insert(p) ^ 1;
        cache.emplace(t, z);
        return z;
    }
    void start(const Family &f) {
        for (auto &l : f.loc) {
            int i = f.var[abs(l.c[0])].first;
            V v{f.base[i] ^ 1};
            for (int x : l.c) {
                auto [k, p] = f.var[abs(x)];
                assert(i == k);
                v.push_back(p ^ (x < 0));
            }
            VT proofs;
            int q = v[0], k = 1;
            for (; k + 2 < int(v.size()); k++) {
                int z = unite(q, v[k]);
                proofs.push_back({q, v[k], z ^ 1});
                q = z;
            }
            assert(k + 2 == int(v.size()));
            proofs.push_back({q, v[k], v[k + 1]});
            root.push_back(std::move(proofs));
            loc.push_back(l.c);
        }
        V p = g.reduce(mo.B);
        for (auto &z : root)
            for (auto &t : z)
                for (int &x : t)
                    x = 2 * p[x / 2] + (x & 1);
        cerr << "bases=" << mo.B << " states=" << g.d.size() << " root groups=" << root.size()
             << "\n";
    }
};
struct Panel {
    Locales &le;
    Graph &g;
    Modulo &m;
    int N, b, first, last;
    VT all;
    unordered_map<int, int> rename;
    unordered_map<T, int, VHash> rows;
    vector<int> inc;
    vector<T> created;
    vector<pair<int, int>> heads;
    Panel(Locales &le, int off)
        : le(le), g(le.g), m(le.mo), N(m.N), b(m.banks.size()), first(off), last(off) {
        rows.reserve(N * 3 / 2);
        rename.reserve(N);
    }
    bool ensure(int q) {
        if (q < m.B)
            return true;
        if (!rename.count(q)) {
            if (int(rename.size()) + m.B >= N)
                return false;
            int ix = m.B + rename.size();
            rename.emplace(q, ix);
            inc.push_back(q);
        }
        return true;
    }
    bool add(T t) {
        if (rows.count(t))
            return true;
        if (int(all.size()) >= N)
            return false;
        for (int u : t)
            if (!ensure(u / 2))
                return false;
        rows.emplace(t, all.size());
        all.push_back(t);
        created.push_back(t);
        return true;
    }
    T next(T t, int k) {
        for (int &x : t)
            x = g.next(x, k);
        return t;
    }
    bool insert(int i) {
        size_t si = inc.size(), cr = created.size(), h = heads.size(), start = all.size();
        bool ok = true;
        for (auto t : le.root[i]) {
            if (!add(t)) {
                ok = false;
                break;
            }
            heads.emplace_back(rows.at(t), i);
        }
        for (size_t a = start; ok && a < all.size(); a++)
            for (int k = 0; k < 3 && ok; k++)
                ok = add(next(all[a], k));
        if (ok && all.size() + heads.size() <= size_t(N)) {
            last = i + 1;
            return true;
        }
        for (; inc.size() > si; inc.pop_back())
            rename.erase(inc.back());
        for (; created.size() > cr; created.pop_back())
            rows.erase(created.back());
        heads.resize(h);
        all.resize(start);
        return false;
    }
    int tr(int q) const {
        int h = q >> 1;
        return h < m.B ? q : 2 * (b * N + rename.at(h)) + (q & 1);
    }
    void emit(string dir) {
        assert(first < last);
        int K = int(heads.size());
        VT col(N);
        for (int i = 0; i < m.B; i++)
            col[i] = g.d[i];
        for (auto [k, p] : rename)
            for (int j = 0; j < 3; j++)
                col[p][j] = tr(g.d[k][j]);
        VT aux = col;
        for (int i = 0; i < m.B; i++)
            aux[i] = {};
        assert(int(m.banks.size()) == b);
        m.banks.push_back(packT(aux, m.w));
        Salida f(dir + ".serie");
        V xyz[3], src[3], succ[3], pos;
        for (auto [x, i] : heads)
            pos.push_back(x);
        int used = all.size();
        for (int j = 0; j < used; j++)
            pos.push_back(j);
        assert(pos.size() <= size_t(N));
        pos.resize(N, 0);
        for (int i = 0; i < N; i++) {
            auto t = all[pos[i]];
            assert((t[0] | t[1] | t[2]) & 1);
            for (int j = 0; j < 3; j++) {
                int q = tr(t[j]);
                xyz[j].push_back(q);
                src[j].push_back((q / 2) % N);
                succ[j].push_back(K + rows.at(next(t, j)));
            }
        }
        f.word(b);
        f.word(K);
        f.raw(primeros(m.B));
        for (int j = 0; j < 3; j++)
            f.raw(pack(xyz[j], m.w));
        for (int j = 0; j < 3; j++) {
            VT d;
            for (int i : src[j])
                d.push_back(col[i]);
            f.raw(packT(d, m.w));
        }
        for (int j = 0; j < 3; j++)
            putroute(f, src[j], 4 * m.w);
        for (int j = 0; j < 3; j++)
            putroute(f, succ[j], 3 * m.w);
        for (int j = 0; j < 3; j++)
            f.raw(serie(xyz[j], K));
        cerr << "panel " << b << " cls " << first << ".." << last << " K=" << K << " cl=" << used
             << " aux=" << rename.size() << " t=" << clock() / 1.e6 << "\n";
    }
};
} // namespace nucleo
