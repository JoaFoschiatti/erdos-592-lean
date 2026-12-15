#pragma once
#include "inversor.h"

namespace nucleo {
struct Directo {
    string name;
    A base;
    vector<string> planes;
    int qr = -1;
    V rp;
};
static vector<Directo> respuestas(const string &path) {
    ifstream f(path);
    string t;
    vector<Directo> d;
    while (f >> t) {
        string desc = t;
        A a;
        if (isdigit(t[0])) {
            Clase s{};
            s[0] = stoi(t);
            for (int j = 1; j < 5; j++) {
                f >> s[j];
                desc += to_string(s[j]);
            }
            a = dominio(s);
        } else {
            string u;
            f >> u;
            a = producto(orientacion(t), expresion(u));
            desc += " " + u;
        }
        int n;
        f >> n;
        assert(n > 0);
        vector<string> p(n);
        for (auto &r : p)
            f >> r;
        d.push_back({desc, a, p, -1, {}});
    }
    return d;
}
static A impares() {
    A d(2);
    d[0].sig.fill(1);
    d[1].acepta = true;
    return d;
}
// Una posible descomposición en el primer segmento y su continuación.
static V concat(Graph &g, const A &a, const A &b) {
    int n = a.size();
    V aux;
    for (int p = 0; p < n; p++) {
        vector<V> ids;
        unordered_map<V, int, VHash> u;
        auto add = [&](V v) {
            auto [it, h] = u.emplace(v, ids.size());
            if (h)
                ids.push_back(std::move(v));
            return it->second;
        };
        add({p});
        A x;
        for (int j = 0; j < (int)ids.size(); j++) {
            V state = ids[j];
            Estado e;
            for (size_t k = 1; k < state.size(); k++)
                e.acepta |= b.at(state[k]).acepta;
            for (int h = 0; h < 3; h++) {
                V v{a[state[0]].sig[h]};
                if (h == 2 && a[state[0]].acepta)
                    v.push_back(0);
                for (size_t k = 1; k < state.size(); k++)
                    v.push_back(b[state[k]].sig[h]);
                sort(v.begin() + 1, v.end());
                v.erase(unique(v.begin() + 1, v.end()), v.end());
                e.sig[h] = add(std::move(v));
            }
            x.push_back(e);
        }
        aux.push_back(g.insert(minimizar(x)));
    }
    return aux;
}
struct Forma {
    V x;
    VT orig;
    V output;
    int start;
    Forma(const Graph &g, int q) {
        unordered_map<int, int> v;
        auto add = [&](int i) {
            auto [it, f] = v.emplace(i, x.size());
            if (f)
                x.push_back(i);
            return it->second;
        };
        add(q);
        for (int j = 0; j < (int)x.size(); j++) {
            T t;
            for (int h = 0; h < 3; h++)
                t[h] = add(g.next(x[j], h));
            orig.push_back(t);
        }
    }
    A estados() const {
        A a;
        for (int i = 0; i < (int)x.size(); i++)
            a.push_back({orig[i], bool(x[i] & 1)});
        return a;
    }
    void llenar(Graph &g, int previo) {
        if (previo < 0) {
            Graph h;
            h.d.clear();
            auto a = estados();
            for (int i = 0; i < (int)x.size(); i++) {
                auto d = orig[i];
                for (int &k : d)
                    k = (2 * k) + ((x[i] ^ x[k]) & 1);
                h.d.push_back(d);
            }
            for (int j = 0; j < (int)x.size(); j++)
                output.push_back(g.insert(h.fetch(2 * j + (x[j] & 1))));
        } else
            output = concat(g, estados(), g.fetch(previo));
        start = output[0];
    }
    void renumera(const V &m) {
        for (int &q : output)
            q = 2 * m[q / 2] + (q & 1);
        start = output.front();
    }
};
struct Principal {
    Graph g;
    int odd = -1, last = -1, espejo = -1, limite = 0;
    vector<Directo> breves;
    vector<vector<Forma>> largos;
    V rest;
    VT deduks, unionPegadas;
    V ids, doms;
    MesaR reflejo{1 << 17};
    Principal(const string &pf, const string &ff) : breves(respuestas(pf)) {
        odd = g.insert(impares());
        auto z = impares();
        rest.push_back(odd);
        for (auto &f : breves) {
            f.qr = g.insert(f.base);
            doms.push_back(f.qr);
            z = producto(z, f.base, true);
            rest.push_back(g.insert(z));
        }
        cerr << "directos " << breves.size() << " sobrantes " << z.size() << endl;
        ifstream a(ff);
        string s;
        while (a >> s) {
            assert(s == "caso");
            Graph h;
            Family b;
            b.load(h, a);
            b.remap(h.reduce());
            vector<Forma> p;
            int q = -1;
            for (int i = int(b.base.size()) - 1; i >= 0; --i) {
                p.emplace_back(h, b.base[i]);
                p.back().llenar(g, q);
                q = p.back().start;
            }
            largos.push_back(std::move(p));
            doms.push_back(q);
            auto x = g.fetch(q);
            z = producto(z, x, true);
            rest.push_back(g.insert(z));
            cerr << "caso " << largos.size() - 1 << " dom " << x.size() << " resto " << z.size()
                 << " size " << g.d.size() << endl;
        }
        last = rest.back();
        Rectangulo r(g, last);
        espejo = r.y[0];
        cerr << "residual " << r.n << " inverso " << r.m << " cruce " << r.n * r.m << endl;
        assert(vacio(producto(g.fetch(last), g.fetch(espejo))));
        V m = g.reduce();
        auto fix = [&](int &i) { i = 2 * m[i / 2] + (i & 1); };
        fix(odd);
        fix(last);
        fix(espejo);
        for (int &x : r.x)
            fix(x);
        for (int &y : r.y)
            fix(y);
        reflejo.cuenta = r.n * r.m;
        reflejo.blocks.push_back(std::move(r));
        for (auto &v : rest)
            fix(v);
        for (auto &v : doms)
            fix(v);
        for (auto &v : breves)
            fix(v.qr);
        for (auto &f : largos)
            for (auto &v : f)
                v.renumera(m);
        for (size_t i = 0; i < doms.size(); i++)
            deduks.push_back({rest[i] ^ 1, doms[i], rest[i + 1]});
        deduks.push_back({last ^ 1, espejo ^ 1, espejo ^ 1});
        limite = g.d.size();
        for (auto &f : largos) {
            int q = -1;
            for (auto &w : f) {
                if (q >= 0)
                    for (size_t k = 0; k < w.x.size(); k++)
                        if (w.x[k] & 1)
                            unionPegadas.push_back(
                                {g.next(w.output[k], 2) ^ 1, w.output[w.orig[k][2]], q});
                q = w.start;
            }
        }
        for (auto &f : breves)
            for (auto &t : f.planes)
                f.rp.push_back(g.insert(producto(impares(), perfil(t))));
        m = g.reduce(limite);
        for (auto &f : breves)
            for (int &q : f.rp) {
                fix(q);
                ids.push_back(q);
            }
        cerr << "limite " << limite << " con perfiles " << g.d.size() << " usos " << ids.size()
             << endl;
        for (auto &v : {deduks, unionPegadas}) {
            Tri c(g);
            for (auto t : v)
                c.add(t, true);
            c.cerrar(2000000);
            cerr << "ternas raiz " << v.size() << " cierre " << c.a.size() << endl;
        }
    }
};
} // namespace nucleo
