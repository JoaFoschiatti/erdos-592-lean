#pragma once
#include "producto.h"

namespace nucleo {
// Primer índice: estado del lenguaje de un segmento.
// Segundo índice: subconjunto de estados que conducen al final al leer
// en orden inverso lo que se lleva leído en el otro eje.
struct Rectangulo {
    V x, y;
    VT a, b;
    vector<V> banderas;
    int n = 0, m = 0;
    V idx;
    Rectangulo(Graph &g, int q) {
        unordered_map<int, int> orig;
        auto putx = [&](int j) {
            auto [it, ins] = orig.emplace(j, x.size());
            if (ins)
                x.push_back(j);
            return it->second;
        };
        putx(q);
        for (size_t i = 0; i < x.size(); i++) {
            T t;
            for (int h = 0; h < 3; h++)
                t[h] = putx(g.next(x[i], h));
            a.push_back(t);
        }
        n = x.size();
        V starts;
        for (int j : x)
            starts.push_back(j & 1);
        unordered_map<V, int, VHash> inverso;
        auto puty = [&](V s) {
            auto [it, ins] = inverso.emplace(s, banderas.size());
            if (ins)
                banderas.push_back(std::move(s));
            return it->second;
        };
        puty(starts);
        for (int j = 0; j < int(banderas.size()); j++) {
            T t;
            for (int h = 0; h < 3; h++) {
                V v(n);
                for (int i = 0; i < n; i++)
                    v[i] = banderas[j][a[i][h]];
                t[h] = puty(std::move(v));
            }
            b.push_back(t);
        }
        m = b.size();
        A r(m);
        for (int j = 0; j < m; j++) {
            r[j].acepta = banderas[j][0];
            r[j].sig = b[j];
        }
        int init = g.insert(r);
        y.resize(m, -1);
        y[0] = init;
        for (int j = 0; j < m; j++) {
            assert(y[j] >= 0);
            for (int h = 0; h < 3; h++) {
                int k = b[j][h], v = g.next(y[j], h);
                assert(y[k] < 0 || y[k] == v);
                y[k] = v;
            }
        }
        idx.resize(n * m);
    }
};
struct MesaR {
    vector<Rectangulo> blocks;
    map<int, int> roots;
    int cuenta = 0, N;
    V flag[2], pred[2], valor;
    array<V, 3> mov[2];
    explicit MesaR(int nn) : N(nn) {}
    int incluye(Graph &g, int q) {
        auto [it, ins] = roots.emplace(q, blocks.size());
        if (ins) {
            blocks.emplace_back(g, q);
            cuenta += blocks.back().n * blocks.back().m;
            if (cuenta > N)
                throw length_error("matriz");
        }
        return it->second;
    }
    void terminar(Graph &g, int B, vector<Solicitud> &s) {
        V red = g.reduce(B);
        for (auto &d : blocks)
            for (int &x : d.y)
                x = 2 * red[x / 2] + (x & 1);
        for (auto &t : s) {
            t.entradas.clear();
            for (auto it = t.giro.rbegin(); it != t.giro.rend(); it++)
                t.entradas.push_back(blocks.at(*it).y[0]);
        }
    }
    void escribir(Salida &f, const Caja &c) {
        assert(c.N == N && !blocks.empty());
        int k = 0;
        for (auto &d : blocks)
            d.idx[0] = k++;
        for (auto &d : blocks)
            for (int i = 1; i < d.m * d.n; i++)
                d.idx[i] = k++;
        assert(cuenta == k);
        valor.resize(N);
        for (int j = 0; j < 2; j++) {
            flag[j].resize(N);
            pred[j].resize(N);
            for (int h = 0; h < 3; h++)
                mov[j][h].resize(N);
        }
        for (auto &d : blocks)
            for (int i = 0; i < d.n; i++)
                for (int j = 0; j < d.m; j++) {
                    int idx = d.idx[i * d.m + j];
                    valor[idx] = d.banderas[j][i];
                    flag[0][idx] = j == 0;
                    flag[1][idx] = i == 0;
                    pred[0][idx] = c.tr(d.x[i]);
                    pred[1][idx] = c.tr(d.y[j]);
                    for (int h = 0; h < 3; h++) {
                        mov[0][h][idx] = d.idx[d.a[i][h] * d.m + j];
                        mov[1][h][idx] = d.idx[i * d.m + d.b[j][h]];
                    }
                }
        auto pad = [&](V &v) { fill(v.begin() + k, v.end(), v[0]); };
        pad(valor);
        f.raw(pack(valor, 1));
        for (int i = 0; i < 2; i++) {
            pad(pred[i]);
            pad(flag[i]);
            f.raw(pack(pred[i], 28));
            f.raw(pack(flag[i], 1));
            for (auto &v : mov[i]) {
                pad(v);
                f.raw(pack(v, 20));
            }
            auto dir = c.dirs(pred[i]);
            c.datos(f, dir);
            putroute(f, dir, c.w * 4);
        }
        for (int i = 0; i < 2; i++)
            for (int h = 0; h < 3; h++) {
                auto &dir = mov[i][h];
                auto send = [&](const V &src, int w) {
                    V col;
                    col.reserve(N);
                    for (int j : dir)
                        col.push_back(src[j]);
                    f.raw(pack(col, w));
                };
                send(flag[i], 1);
                send(valor, 1);
                for (auto &x : mov[1 - i])
                    send(x, 20);
                putroute(f, dir, 110);
            }
        f.word(blocks.size());
        f.raw(serie(pred[0], blocks.size()));
        f.raw(serie(pred[1], blocks.size()));
    }
};
struct Volteadas {
    const Graph &base;
    const Family &a;
    int b, m, N, B;
    Volteadas(const Graph &base, const Family &a, int b, int m)
        : base(base), a(a), b(b), m(m), N(1 << m), B(base.d.size()) {}
    bool grupo(int ini, int fin, const string &name = "", int bloq = 104) {
        Graph g;
        g.d = base.d;
        vector<Solicitud> s;
        Plano p;
        MesaR inv(N);
        try {
            for (int i = ini; i < fin; i++) {
                auto &x = a.profiles[i];
                assert(x.op[0] == '~');
                auto z = primaria(a, x, p);
                for (int q : z.entradas)
                    z.giro.push_back(inv.incluye(g, q));
                s.push_back(std::move(z));
            }
            inv.terminar(g, B, s);
            if (p.cells.size() > 16384)
                throw length_error("nodos");
            Letras u(g, p);
            u.make();
            Caja c(g, m, b, B);
            Soporte w(p, u, N);
            Efecto e(g, N);
            for (auto &x : s)
                e.ingresa(x.entradas, u.role(x.programa));
            e.cierre();
            if (!name.empty()) {
                cerr << "espejo " << b << " " << ini << ".." << fin << " ternas " << w.tr.a.size()
                     << " nodos " << w.L << " giros " << inv.cuenta << " prod " << e.rows.size()
                     << " t=" << clock() / 1.e6 << "\n";
                Salida db(name + ".extra");
                c.put(db);
                w.escribir(name, c);
                Salida f(name + ".prod");
                e.sale(f, c);
                peticiones(name, s, p, bloq);
                Salida es(name + ".esp");
                inv.escribir(es, c);
            }
            return true;
        } catch (const length_error &e) {
            if (!name.empty())
                cerr << "demasiado grande: " << e.what() << "\n";
            return false;
        }
    }
};
} // namespace nucleo
