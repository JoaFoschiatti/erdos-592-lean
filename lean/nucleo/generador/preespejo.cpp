#include "inversor.h"
using namespace nucleo;

void reflejadas(int idx, const Graph &g, const Family &a, const string &dir) {
    Family f;
    f.base = a.base;
    f.var = a.var;
    V indices;
    for (int i = 0; i < (int)a.profiles.size(); i++)
        if (a.profiles[i].op[0] == '~') {
            indices.push_back(i);
            f.profiles.push_back(a.profiles[i]);
        }
    if (indices.empty())
        return;
    string stem = dir + "/P" + to_string(idx), dest = dir + "/E" + to_string(idx);
    string row;
    int b = 0;
    ifstream p(stem + ".tabla");
    while (getline(p, row)) {
        istringstream in(row);
        in >> b;
    }
    assert(b > 0);
    b++;
    ofstream h(dest + ".tabla.tmp");
    int n = indices.size();
    int pos = 0;
    cerr << "grupo " << idx << " total " << n << " banco " << b << "\n";
    while (pos < n) {
        Volteadas v(g, f, b, dim[idx]);
        int hi = min(700, n - pos), k = 0, bloque = 104;
        if (v.grupo(pos, pos + hi))
            k = hi;
        while (hi - k > max(hi / 20, 2) || !k) {
            if (hi <= 1 && !k)
                throw runtime_error("Regla reflejada demasiado grande");
            int m = (hi + k) / 2;
            if (v.grupo(pos, pos + m))
                k = m;
            else
                hi = m;
        }
        if (!v.grupo(pos, pos + k, stem + "-" + to_string(b), bloque))
            throw runtime_error("Imposible emitir los datos");
        h << b << " " << bloque << " 1";
        for (int i = pos; i < pos + k; i++)
            h << " " << indices[i];
        h << "\n";
        pos += k;
        b++;
    }
    h.close();
    if (rename((dest + ".tabla.tmp").c_str(), (dest + ".tabla").c_str()))
        throw runtime_error("No se pudo guardar");
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    ifstream f(argv[1]);
    assert(f);
    string t;
    int i = 0;
    while (f >> t) {
        assert(t == "caso");
        Graph g;
        Family a;
        a.load(g, f);
        a.remap(g.reduce());
        reflejadas(i++, g, a, argv[2]);
    }
    assert(i == 20);
}
