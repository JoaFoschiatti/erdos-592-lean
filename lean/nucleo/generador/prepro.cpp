// Generación no fiable de testigos de programas, productos y cláusulas.
// Cada fila deberá ser validada por el núcleo de Lean.
#include "producto.h"
using namespace nucleo;

int numLocales(const string &stem) {
    ifstream h(stem + ".tabla");
    int n = 0, i, k;
    while (h >> i >> k) {
        n++;
        assert(i == n);
    }
    if (!n)
        throw runtime_error("Falta la tabla local");
    return n;
}
static void prepara(int idx, const Graph &g, const Family &a, const string &dir) {
    int m = dim[idx], b = numLocales(dir + "/L" + to_string(idx)) + 1;
    string name = dir + "/P" + to_string(idx);
    Family f;
    f.base = a.base;
    f.var = a.var;
    V indices;
    for (int i = 0; i < int(a.profiles.size()); i++) {
        if (a.profiles[i].op[0] == '~')
            continue;
        f.profiles.push_back(a.profiles[i]);
        indices.push_back(i);
    }
    ofstream h(name + ".tabla.tmp");
    assert(h);
    int pos = 0, total = f.profiles.size(), tam = min(512, (1 << m) / 145);
    int ultimo = b;
    cerr << "Grupo " << idx << " directos " << total << " de " << a.profiles.size() << "\n";
    while (pos < total) {
        Conjunto c(g, f, m, b);
        int hi = min(total - pos, max(tam, 16));
        int paso = 0, bloque = 104;
        if (c.grupo(pos, pos + hi)) {
            paso = hi;
            while (hi < total - pos) {
                hi = min(total - pos, hi + max(8, hi / 3));
                if (c.grupo(pos, pos + hi))
                    paso = hi;
                else
                    break;
            }
        }
        while (hi - paso > max(3, hi / 24) || !paso) {
            if (hi <= 1 && !paso)
                throw runtime_error("No cabe una sola regla");
            int q = (hi + paso) / 2;
            if (c.grupo(pos, pos + q))
                paso = q;
            else
                hi = q;
        }
        string file = name + "-" + to_string(b);
        if (!c.grupo(pos, pos + paso, file, bloque))
            throw runtime_error("No se pudo generar un grupo");
        h << b << " " << bloque << " " << 0;
        for (int j = pos; j < pos + paso; j++)
            h << " " << indices[j];
        h << "\n";
        pos += paso;
        tam = paso;
        b++;
    }
    h.close();
    if (rename((name + ".tabla.tmp").c_str(), (name + ".tabla").c_str()))
        throw runtime_error("No se pudo cerrar el archivo");
    cerr << "Listo P" << idx << " bancos " << ultimo << ".." << b - 1 << "\n";
}
int main(int argc, char **argv) {
    if (argc < 3)
        return 2;
    ifstream f(argv[1]);
    assert(f);
    string s;
    int j = 0;
    set<int> ids;
    for (int i = 3; i < argc; i++)
        ids.insert(stoi(argv[i]));
    while (f >> s) {
        assert(s == "caso");
        Graph g;
        Family a;
        a.load(g, f);
        if (ids.empty() || ids.count(j)) {
            a.remap(g.reduce());
            prepara(j, g, a, argv[2]);
        }
        j++;
    }
    assert(j == 20);
}
