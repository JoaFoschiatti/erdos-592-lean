// Preparación de pruebas de resolución. El resultado no es una premisa.
// Cada paso se vuelve a comprobar como término de prueba en Lean.
#include "cadenas.h"
using namespace nucleo;
static void escribe(const string &name, const vector<Item> &s) {
    Salida f(name);
    f.word(s.size());
    for (auto &t : s)
        regla(f, t.c);
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    ifstream f(argv[1]);
    assert(f);
    int t = 0;
    string u;
    while (f >> u) {
        assert(u == "caso");
        Graph g;
        Family a;
        a.load(g, f);
        string stem = string(argv[2]) + "/R" + to_string(t);
        V x, y;
        for (int i = 0; i < (int)a.loc.size(); i++)
            x.push_back(2 * path(i, a.loc.size()));
        for (int i = 0; i < (int)a.profiles.size(); i++)
            y.push_back(2 * path(i, a.profiles.size()) + 1);
        Cadenas c(a);
        c.create(x, y);
        c.save(stem);
        escribe(stem + ".locales", a.loc);
        escribe(stem + ".perfiles", a.profiles);
        t++;
    }
    assert(t == 20);
}
