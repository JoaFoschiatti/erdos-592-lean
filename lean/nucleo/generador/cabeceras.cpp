#include "arriba.h"
using namespace nucleo;
static void ventana(const string &name, const Graph &g, int m) {
    Salida f(name);
    f.word(m);
    for (int h = 0; h < 3; h++) {
        V v(1 << m);
        for (int i = 0; i < (int)g.d.size() && i < (1 << m); i++)
            v[i] = g.d[i][h];
        f.raw(serie(v));
    }
}
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    Principal p(argv[1], argv[2]);
    string stem = string(argv[3]) + "/U";
    int m = red::log2up(p.limite);
    ventana(stem + ".ventana", p.g, m);
    ifstream h(argv[2]);
    int j = 0, tag = 0;
    string s;
    while (h >> s) {
        assert(s == "caso");
        Graph g;
        Family f;
        f.load(g, h);
        f.remap(g.reduce());
        int l = 0;
        for (auto &z : p.largos.at(j))
            for (int i : z.x)
                l = max(l, i / 2 + 1);
        int a = red::log2up(l);
        string base = stem + "-c" + to_string(j);
        ventana(base + ".ventana", g, a);
        Salida d(base + ".moldes");
        auto &vs = p.largos[j];
        d.word(vs.size());
        vector<V> ta;
        for (int k = 0; k < int(vs.size()); k++) {
            auto &z = vs[k];
            V indices(z.x.size());
            if (k > 0) {
                for (int i = 0; i < int(z.x.size()); i++)
                    if (z.x[i] & 1) {
                        indices[i] = tag;
                        T t{p.g.next(z.output[i], 2) ^ 1, z.output[z.orig[i][2]], vs[k - 1].start};
                        assert(t == p.unionPegadas.at(tag));
                        tag++;
                    }
            }
            ta.push_back(std::move(indices));
        }
        for (int i = int(vs.size()) - 1; i >= 0; i--) {
            auto &z = vs[i];
            assert(z.x[0] == f.base[vs.size() - 1 - i]);
            d.word(z.x.size());
            d.raw(serie(z.x));
            d.raw(serie(z.output));
            for (int h = 0; h < 3; h++) {
                V u;
                for (auto v : z.orig)
                    u.push_back(v[h]);
                d.raw(serie(u));
            }
            d.raw(serie(ta[i]));
        }
        cerr << "ventana " << j << " m=" << a << " estado " << vs.back().start << endl;
        j++;
    }
    assert(j == 20 && tag == (int)p.unionPegadas.size());
}
