// Las pruebas locales se producen en el orden del certificado.
#include "colecciones.h"
using namespace nucleo;
int main(int argc, char **argv) {
    if (argc < 3)
        return 2;
    ifstream f(argv[1]);
    assert(f);
    string s;
    int idx = 0;
    while (f >> s) {
        assert(s == "caso" && idx < 20);
        if (argc > 3 && stoi(argv[3]) != idx) {
            while (getline(f, s) && s != "fin") {
            }
            idx++;
            continue;
        }
        Graph g;
        Family a;
        a.load(g, f);
        a.remap(g.reduce());
        string stem = string(argv[2]) + "/L" + to_string(idx);
        cerr << "grupo " << idx << " " << a.name << " m=" << dim[idx] << "\n";
        Modulo mo(dim[idx], stem, g);
        lote(a, stem);
        Locales l(g, mo);
        l.start(a);
        int t = 0;
        ofstream files(stem + ".tabla.tmp");
        while (t < int(l.root.size())) {
            Panel p(l, t);
            int fin = t;
            while (fin < int(l.root.size()) && p.insert(fin))
                ++fin;
            if (fin == t)
                throw runtime_error("Una regla excede la capacidad del panel");
            string name = stem + "-" + to_string(p.b);
            p.emit(name);
            int parts = 0, off = 0;
            while (t < fin) {
                int r = t, n = 0;
                while (r < fin && r - t < 1100 && n + int(l.root[r].size()) <= 4200) {
                    n += l.root[r].size();
                    r++;
                }
                assert(r > t);
                Salida datos(name + "-" + to_string(parts++) + ".lc");
                datos.word(off);
                grupo(datos, l, a, t, r);
                off += n;
                t = r;
            }
            files << p.b << " " << parts << "\n";
        }
        mo.save();
        files.close();
        if (rename((stem + ".tabla.tmp").c_str(), (stem + ".tabla").c_str()))
            return 3;
        idx++;
    }
    assert(idx == 20);
}
