#pragma once
#include "estados.h"
namespace nucleo {
using Cuatro = array<int, 4>;
struct Caja {
    const Graph &g;
    int m, N, b, B, w;
    VT col;
    Caja(const Graph &gr, int m_, int b_, int B_, int w_ = WIDTH)
        : g(gr), m(m_), N(1 << m_), b(b_), B(B_), w(w_) {
        if (int(g.d.size()) > N)
            throw length_error("banco");
        assert(w == 28 && b > 0 && b + 1 <= (1 << (w - m - 1)));
        col.resize(N);
        for (int i = 0; i < (int)g.d.size(); i++)
            for (int j = 0; j < 3; j++)
                col[i][j] = tr(g.d[i][j]);
    }
    int tr(int q) const {
        assert(q >= 0 && q / 2 < int(g.d.size()));
        return q / 2 < B ? q : 2 * b * N + q;
    }
    void put(Salida &f) const {
        VT a = col;
        for (int i = 0; i < B; i++)
            a[i] = {};
        f.raw(packT(a, w));
    }
    V dirs(V a) const {
        for (int &x : a) {
            int k = x / 2 % N;
            assert((k < B ? 0 : b) == x / 2 / N);
            x = k;
        }
        return a;
    }
    void datos(Salida &out, const V &src) const {
        VT d;
        d.reserve(N);
        for (int j : src)
            d.push_back(col.at(j));
        out.raw(packT(d, w));
    }
};
// Cierre de las ternas por las tres letras. Los índices solo proponen
// desplazamientos que el núcleo comprueba por separado.
struct Tri {
    const Graph &g;
    VT a;
    unordered_map<T, int, VHash> rows;
    Tri(const Graph &g) : g(g) {}
    void add(T t, bool root = false) {
        bool fresh = rows.emplace(t, a.size()).second;
        if (root || fresh)
            a.push_back(t);
    }
    T next(T t, int j) const {
        for (int &x : t)
            x = g.next(x, j);
        return t;
    }
    void cerrar(int N) {
        for (size_t j = 0; j < a.size(); j++) {
            if (a.size() > size_t(N))
                throw length_error("ternas");
            auto t = a[j];
            assert((t[0] | t[1] | t[2]) & 1);
            for (int h = 0; h < 3; h++)
                add(next(t, h));
        }
    }
    void sale(Salida &f, const Caja &c, int K = 0) const {
        int N = c.N;
        V xyz[3], s[3], sig[3];
        for (int i = 0; i < N; i++) {
            auto t = a[i < int(a.size()) ? i : 0];
            for (int j = 0; j < 3; j++) {
                xyz[j].push_back(c.tr(t[j]));
                sig[j].push_back(rows.at(next(t, j)));
            }
        }
        f.word(c.b);
        f.word(K);
        f.raw(primeros(c.B));
        for (int j = 0; j < 3; j++) {
            f.raw(pack(xyz[j], c.w));
            s[j] = c.dirs(xyz[j]);
        }
        for (int j = 0; j < 3; j++)
            c.datos(f, s[j]);
        for (int j = 0; j < 3; j++)
            putroute(f, s[j], 4 * c.w);
        for (int j = 0; j < 3; j++)
            putroute(f, sig[j], 3 * c.w);
        for (int j = 0; j < 3; j++)
            f.raw(serie(xyz[j], K));
    }
};
struct Soporte {
    Plano &p;
    Letras &u;
    int m, n, L;
    Tri tr;
    V tail, hit, miss, tag;
    Soporte(Plano &p_, Letras &u_, int N)
        : p(p_), u(u_), m(red::log2up(p.cells.size())), n(1 << m), L(p.cells.size()), tr(u.g) {
        if (m > 14 || 2 * n > N)
            throw length_error("nodos");
        for (int i = 0; i < n; i++) {
            int j = i < L ? i : 0;
            auto z = p.cells[j];
            tail.push_back(z.tail);
            hit.push_back(p.good[j]);
            miss.push_back(p.bad[j]);
            int k = z.key() + ((p.flags(j) & 3) << 26);
            assert(k >= 0 && k < (1 << 28));
            tag.push_back(k);
        }
        for (int j = 0; j < 2; j++)
            for (int i = 0; i < n; i++) {
                int k = i < L ? i : 0, s = hit[i];
                auto x = p.cells[k];
                int t = x.kind == 3 && x.stop && !x.q ? tail[i] : s;
                auto q = [&](int p) { return j ? u.q1(p) : u.q(p); };
                tr.add({(j ? u.q2(k) : u.q1(k)) ^ 1, q(s), q(t)}, true);
            }
        tr.cerrar(N);
    }
    void escribir(const string &name, Caja &c) const {
        Salida t(name + ".serie");
        tr.sale(t, c);
        Salida f(name + ".placa");
        f.word(m);
        V r[4], id(n);
        for (int i = 0; i < n; i++) {
            int k = i < L ? i : 0;
            r[0].push_back(tag[i]);
            r[1].push_back(c.tr(u.q(k)));
            r[2].push_back(c.tr(u.q1(k)));
            r[3].push_back(c.tr(u.q2(k)));
            id[i] = i;
        }
        auto nodos = [&](const V &v) {
            for (auto &a : r) {
                V z;
                for (int i : v)
                    z.push_back(a[i]);
                f.raw(pack(z, 28));
            }
        };
        nodos(id);
        nodos(tail);
        nodos(hit);
        nodos(miss);
        putroute(f, tail, 126);
        putroute(f, hit, 112);
        putroute(f, miss, 112);
        V q = r[1];
        q.resize(c.N);
        f.raw(pack(q, c.w));
        auto fuente = c.dirs(q);
        c.datos(f, fuente);
        putroute(f, fuente, 4 * c.w);
        f.word(n);
        f.raw(serie(r[0]));
        f.raw(serie(r[3]));
    }
};
void escribirInicio(Salida &f, const Plano &p, const string &t) {
    auto v = Plano::leer(t);
    f.word(v.size());
    for (auto &u : v) {
        f.word(u.ca);
        f.word(u.cb);
        f.word(!u.derecha);
        f.word(u.pasa);
    }
    for (int x : p.plans.at(p.ix.at(t)))
        f.word(x);
}
} // namespace nucleo
