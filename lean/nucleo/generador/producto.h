#pragma once
#include "paneles.h"
#include "colecciones.h"

namespace nucleo {
// Una terna describe un predicado de segmento, un estado de la lectura
// y una referencia al resto de la lista de segmentos.
struct Efecto {
    const Graph &g;
    int n;
    vector<pair<int, int>> ctl{{0, 0}};
    map<pair<int, int>, int> ind;
    VT rows;
    unordered_map<T, int, VHash> pos;
    int K = 0;
    Efecto(const Graph &g_, int n_) : g(g_), n(n_) {}
    void add(T t, bool root = false) {
        if (root || pos.find(t) == pos.end()) {
            if ((int)rows.size() >= n)
                throw length_error("productos");
            pos.emplace(t, rows.size());
            rows.push_back(t);
        }
    }
    void ingresa(const V &v, const T &aceptan) {
        assert(!v.empty());
        int id = 0;
        for (int j = int(v.size()) - 1; j > 0; j--) {
            auto e = make_pair(v[j], id);
            auto [it, k] = ind.emplace(e, ctl.size());
            if (k)
                ctl.push_back(e);
            id = it->second;
        }
        for (int r : aceptan)
            add({v[0], r, id}, true);
    }
    T after(T t, int h) const {
        if (h < 3) {
            int p = g.next(t[0], h);
            if (p)
                return {p, g.next(t[1], h), t[2]};
        } else if ((t[0] & 1) && t[2]) {
            auto [q, id] = ctl.at(t[2]);
            return {q, g.next(t[1], 2), id};
        }
        return t;
    }
    void cierre() {
        K = rows.size();
        if (int(ctl.size()) > n)
            throw length_error("hilos");
        for (int i = 0; i < int(rows.size()); i++) {
            auto t = rows[i];
            if (!t[2] && (t[0] & 1) && !(t[1] & 1))
                throw runtime_error("Producto no incluido");
            for (int h = 0; h < 4; h++)
                add(after(t, h));
        }
    }
    void sale(Salida &f, const Caja &c) const {
        assert(n == c.N);
        V t[3], s[2], v[3], l[2], k[4], p;
        for (int i = 0; i < n; i++) {
            auto u = rows.at(i < int(rows.size()) ? i : 0);
            int j = u[2];
            p.push_back(j);
            t[0].push_back(c.tr(u[0]));
            t[1].push_back(c.tr(u[1]));
            t[2].push_back(j);
            v[0].push_back(j);
            v[1].push_back(c.tr(ctl[j].first));
            v[2].push_back(ctl[j].second);
            for (int h = 0; h < 4; h++)
                k[h].push_back(pos.at(after(u, h)));
            auto e = ctl.at(i < int(ctl.size()) ? i : 0);
            l[0].push_back(c.tr(e.first));
            l[1].push_back(e.second);
        }
        f.word(c.b);
        f.raw(primeros(c.B));
        for (auto &u : t)
            f.raw(pack(u, 28));
        for (int i = 0; i < 2; i++) {
            s[i] = c.dirs(t[i]);
            c.datos(f, s[i]);
        }
        for (auto &u : s)
            putroute(f, u, 112);
        for (int i = 0; i < 3; i++)
            putroute(f, k[i], 84);
        for (auto &u : l)
            f.raw(pack(u, 28));
        for (auto &u : v)
            f.raw(pack(u, 28));
        putroute(f, p, 84);
        putroute(f, k[3], 84);
        f.word(K);
        for (auto &u : t)
            f.raw(serie(u, K));
        f.word(ctl.size());
        for (auto &u : l)
            f.raw(serie(u, ctl.size()));
    }
};
struct Solicitud {
    string texto;
    V req, giro, entradas;
    int programa;
};
Solicitud primaria(const Family &a, const Item &x, Plano &p) {
    string t = x.op;
    if (t[0] == '~')
        t = t.substr(1);
    Solicitud s{t, V(a.base.size()), {}, a.base, p.insertar(t)};
    for (int i : x.c) {
        assert(i < 0);
        auto [j, q] = a.var.at(-i);
        assert(!s.req[j]);
        s.req[j] = 2 * (-i);
        s.entradas[j] = q;
    }
    return s;
}
void peticiones(const string &base, const vector<Solicitud> &s, const Plano &p, int bloque) {
    for (int i = 0; i < int(s.size()); i += bloque) {
        Salida f(base + "-" + to_string(i / bloque) + ".ped");
        int k = min(int(s.size()), i + bloque);
        f.word(3 * i);
        f.word(k - i);
        for (int j = i; j < k; j++) {
            auto &v = s[j];
            f.word(v.req.size());
            for (int l : v.req)
                f.word(l);
            f.word(v.giro.size());
            for (int l : v.giro)
                f.word(l);
            escribirInicio(f, p, v.texto);
        }
    }
}
struct Conjunto {
    const Graph &base;
    const Family &familia;
    int m, b;
    int B, N;
    Conjunto(const Graph &g, const Family &f, int m_, int b_)
        : base(g), familia(f), m(m_), b(b_), B(g.d.size()), N(1 << m_) {}
    void preparar(Graph &g, Plano &p, vector<Solicitud> &s, int ini, int fin) const {
        g.d = base.d;
        for (int i = ini; i < fin; i++) {
            auto &x = familia.profiles.at(i);
            if (x.op[0] == '~')
                throw length_error("reflejo");
            s.push_back(primaria(familia, x, p));
        }
    }
    bool grupo(int ini, int fin, const string &name = "", int bloque = 128) const {
        Graph g;
        Plano p;
        vector<Solicitud> s;
        try {
            preparar(g, p, s, ini, fin);
            if (p.cells.size() > 16384)
                throw length_error("celdas");
            Letras u(g, p);
            u.make();
            Caja c(g, m, b, B);
            Soporte w(p, u, c.N);
            Efecto e(g, N);
            for (auto &x : s)
                e.ingresa(x.entradas, u.role(x.programa));
            e.cierre();
            if (!name.empty()) {
                cerr << "p " << b << " " << ini << ".." << fin << " ternas " << w.tr.a.size()
                     << " nodos " << w.L << " prod " << e.rows.size() << " ctrl " << e.ctl.size()
                     << " t " << clock() / 1.e6 << "\n";
                Salida db(name + ".extra");
                c.put(db);
                w.escribir(name, c);
                Salida f(name + ".prod");
                e.sale(f, c);
                peticiones(name, s, p, bloque);
            }
            return true;
        } catch (const length_error &e) {
            if (!name.empty())
                cerr << "excedido " << e.what() << "\n";
            return false;
        }
    }
};
} // namespace nucleo
