#pragma once
#include "bloques.h"

namespace nucleo {

int signo(int x) {
    assert(x);
    return 2 * (abs(x) - 1) + (x < 0);
}
V literales(const V &c) {
    V r;
    for (int x : c)
        r.push_back(signo(x));
    sort(r.begin(), r.end());
    r.erase(unique(r.begin(), r.end()), r.end());
    return r;
}

void cabecera(Salida &f, const Family &a) {
    V var;
    for (int i = 1; i < int(a.var.size()); i++) {
        auto [j, q] = a.var[i];
        assert(j < 32 && q < (1 << 26));
        var.push_back((j << 26) + q);
    }
    f.word(a.base.size());
    f.raw(serie(a.base));
    f.raw(serie(var));
}
void regla(Salida &f, const V &v) {
    f.word(v.size());
    for (int x : v)
        f.word(signo(x));
}
void grupo(Salida &f, const Locales &le, const Family &a, int l, int r) {
    f.word(r - l);
    for (int i = l; i < r; i++) {
        int k = a.var[abs(le.loc[i].front())].first;
        f.word(k);
        regla(f, le.loc[i]);
    }
}
void lote(const Family &a, const string &stem) {
    Salida d(stem + ".cab");
    cabecera(d, a);
}
} // namespace nucleo
