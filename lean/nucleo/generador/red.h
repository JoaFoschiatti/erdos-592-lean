#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;

namespace red {
using V = vector<int>;
using U = uint64_t;
using Bits = vector<U>;
struct Giro {
    int d;
    Bits L, R;
    explicit Giro(int n = 0, int s = 0) : d(s), L((n + 63) / 64), R((n + 63) / 64) {}
    void place(int j, int i) {
        if (i == j)
            return;
        assert(abs(i - j) == d);
        if (i > j)
            R[j >> 6] |= U(1) << (j % 64);
        else
            L[i >> 6] |= U(1) << (i % 64);
    }
    bool empty() const {
        for (U i : L)
            if (i)
                return false;
        for (U i : R)
            if (i)
                return false;
        return true;
    }
};
int log2up(int n) {
    int k = 0;
    while ((1 << k) < n)
        ++k;
    return k;
}
// La tabla de destino puede pedir la misma fuente más de una vez.
// Se compactan las entradas usadas, se replican por intervalos y
// se aplica una permutación mediante una red de Beneš.
struct Ruta {
    vector<Giro> g;
    int n;
    explicit Ruta(int N) : n(N) { assert(n > 0 && (n & (n - 1)) == 0); }
    void perm(const V &p, int offset, int level, int flag) {
        int m = int(p.size()), d = 1 << level;
        if (m == 1)
            return;
        auto coord = [&](int j) { return flag + j * d; };
        int first = offset + level, last = int(g.size()) - level - 1;
        if (m == 2) {
            for (int i : {0, 1})
                g[first].place(coord(i), coord(p[i]));
            return;
        }
        V inv(m), color(m, -1), pending;
        for (int i = 0; i < m; i++)
            inv[p[i]] = i;
        for (int i = 0; i < m; i++)
            if (color[i] < 0) {
                color[i] = 0;
                pending.push_back(i);
                while (!pending.empty()) {
                    int j = pending.back();
                    pending.pop_back();
                    for (int k : {j ^ 1, inv[p[j] ^ 1]}) {
                        if (color[k] >= 0) {
                            assert(color[k] != color[j]);
                            continue;
                        }
                        color[k] = color[j] ^ 1;
                        pending.push_back(k);
                    }
                }
            }
        V sub[2] = {V(m / 2), V(m / 2)};
        for (int i = 0; i < m; i++) {
            int c = color[i];
            sub[c][i >> 1] = p[i] >> 1;
            g[first].place(coord((p[i] & ~1) + c), coord(p[i]));
            g[last].place(coord(i), coord((i & ~1) + c));
        }
        perm(sub[0], offset, level + 1, flag);
        perm(sub[1], offset, level + 1, flag + d);
    }
    void permutation(const V &p) {
        int m = log2up(n), a = g.size();
        if (!m)
            return;
        for (int i = 0; i < m; i++)
            g.emplace_back(n, 1 << i);
        for (int i = m - 2; i >= 0; i--)
            g.emplace_back(n, 1 << i);
        perm(p, a, 0, 0);
    }
    void make(const V &p) {
        assert(p.size() == size_t(n));
        g.clear();
        vector<V> use(n);
        for (int i = 0; i < n; i++) {
            assert(0 <= p[i] && p[i] < n);
            use[p[i]].push_back(i);
        }
        V a, b, c(n);
        int r = 0;
        for (int i = 0; i < n; i++)
            if (use[i].size()) {
                int k = a.size();
                a.push_back(i);
                for (int z : use[i]) {
                    b.push_back(k);
                    c[z] = r++;
                }
            }
        if (a.size() == size_t(n))
            permutation(p);
        else {
            for (int d = 1; d < n; d *= 2) {
                Giro first(n, d);
                for (int k = 0; k < int(a.size()); k++) {
                    int j = (a[k] & ~d) | (k & d);
                    first.place(j, a[k]);
                    a[k] = j;
                }
                if (!first.empty())
                    g.push_back(std::move(first));
            }
            vector<Giro> spr;
            V u(n);
            iota(u.begin(), u.end(), 0);
            for (int d = 1; d < n; d *= 2) {
                Giro stage(n, d);
                for (int k = 0; k < n; k++) {
                    int i = u[k], j = (i & ~d) | (b[k] & d);
                    stage.place(i, j);
                    u[k] = j;
                }
                if (!stage.empty())
                    spr.push_back(std::move(stage));
            }
            for (auto it = spr.rbegin(); it != spr.rend(); it++)
                g.push_back(std::move(*it));
            permutation(c);
        }
        g.erase(remove_if(g.begin(), g.end(), [](auto &z) { return z.empty(); }), g.end());
        V val(n), res(n);
        iota(val.begin(), val.end(), 0);
        for (auto &z : g) {
            for (int i = 0; i < n; i++) {
                int j = i - z.d;
                bool r = (z.R[i / 64] >> (i % 64)) & 1,
                     l = j >= 0 && ((z.L[j / 64] >> (j % 64)) & 1);
                assert(!(r && l));
                res[i] = val[l ? j : r ? i + z.d : i];
            }
            val.swap(res);
        }
        assert(val == p);
    }
};
struct Salida {
    ofstream f;
    explicit Salida(const string &file) : f(file, ios::binary) {
        f.exceptions(ios::failbit | ios::badbit);
    }
    void word(uint32_t x) {
        unsigned char v[4];
        for (int i = 0; i < 4; ++i)
            v[i] = static_cast<unsigned char>(x >> (8 * i));
        f.write(reinterpret_cast<const char *>(v), 4);
    }
    void raw(const Bits &b) {
        size_t n = b.size();
        while (n && b[n - 1] == 0)
            --n;
        word(n * 8);
        if (!n)
            return;
        const uint64_t uno = 1;
        if (*reinterpret_cast<const unsigned char *>(&uno) == 1)
            f.write(reinterpret_cast<const char *>(b.data()), n * 8);
        else
            for (size_t i = 0; i < n; i++) {
                word(uint32_t(b[i]));
                word(uint32_t(b[i] >> 32));
            }
    }
    void ruta(const Ruta &r) {
        word(r.g.size());
        for (auto &z : r.g) {
            word(z.d);
            raw(z.L);
            raw(z.R);
        }
    }
};
} // namespace red
