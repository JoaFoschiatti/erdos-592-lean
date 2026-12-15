// Montaje del certificado superior. Todos estos datos son candidatos.
#include "arriba.h"
using namespace nucleo;
constexpr int M = 17, N = 1 << M;
// Los primeros B estados son comunes. Las restas más grandes se
// asignan a bancos consecutivos. Las secciones que cruzan el límite
// entre dos de ellos especifican el banco que corresponde a cada fila.
struct Superior {
    Principal p;
    string stem;
    Graph todo;
    int B, ancho, fase = 1, total = 0;
    VT raices;
    vector<pair<int, int>> rangos;
    ofstream plan;
    Superior(const string &perfiles, const string &factores, const string &out)
        : p(perfiles, factores), stem(out + "/U"), B(p.g.d.size()), ancho(N - B),
          plan(out + "/U.tabla.tmp") {
        assert(B < N);
        todo.d = p.g.d;
        todo.d.resize(N);
    }
    void primarias() {
        Family a;
        a.base = {1};
        int i = 0;
        for (auto &d : p.breves)
            for (int j = 0; j < int(d.planes.size()); j++) {
                a.var.emplace_back(0, d.rp[j]);
                a.profiles.push_back({d.planes[j], {-(++i)}, {}});
            }
        assert(i == int(p.ids.size()));
        lote(a, stem);
        int pos = 0;
        const int bloque = 104;
        while (pos < i) {
            Conjunto c(p.g, a, M, fase);
            int k = 0, hi = min(1100, i - pos);
            if (c.grupo(pos, pos + hi))
                k = hi;
            while (hi - k > max(3, hi / 24) || !k) {
                if (hi <= 1 && !k)
                    throw runtime_error("No cabe el programa");
                int m = (k + hi) / 2;
                if (c.grupo(pos, pos + m))
                    k = m;
                else
                    hi = m;
            }
            if (!c.grupo(pos, pos + k, stem + "-" + to_string(fase), bloque))
                throw runtime_error("No se pudo producir el grupo");
            plan << "p " << fase << " " << k << " " << bloque << "\n";
            pos += k;
            fase++;
        }
        todo.d.resize(fase * N);
    }
    int id(int x) const { return (fase + x / ancho) * N + B + x % ancho; }
    int anexar(const A &r) {
        if (vacio(r))
            return 0;
        int lo = total, n = int(r.size());
        if ((size_t)id(lo + n - 1) >= todo.d.size())
            todo.d.resize((id(lo + n - 1) / N + 1) * N);
        for (int i = 0; i < n; i++) {
            T t = r[i].sig;
            for (int &j : t)
                j = 2 * id(lo + j) + (r[j].acepta ^ r[i].acepta);
            todo.d[id(lo + i)] = t;
        }
        total += n;
        return 2 * id(lo) + r[0].acepta;
    }
    void restas() {
        V dist;
        for (auto &d : p.breves) {
            A r = d.base;
            int ini = d.qr, desde = total;
            dist.push_back(raices.size());
            dist.push_back(d.rp.size());
            for (int q : d.rp) {
                auto a = p.g.fetch(q);
                auto b = producto(r, a, true);
                int ptr = total, sig = anexar(b);
                raices.push_back({ini ^ 1, q, sig});
                rangos.emplace_back(desde, total);
                ini = sig;
                r = std::move(b);
                desde = ptr;
            }
            assert(ini == 0);
        }
        Salida f(stem + ".rangos");
        f.raw(serie(dist));
        cerr << "raices " << raices.size() << " estados " << total << " bancos "
             << todo.d.size() / N << endl;
    }
    struct Grupo {
        Superior &p;
        int l, r, low, high;
        VT states;
        unordered_map<T, int, VHash> ids;
        explicit Grupo(Superior &p, int start)
            : p(p), l(start), r(start), low(p.rangos[start].first), high(low) {
            ids.reserve(N * 3 / 2);
        }
        void add(T t) {
            if (ids.emplace(t, states.size()).second)
                states.push_back(t);
        }
        T next(T t, int h) {
            for (int &x : t)
                x = p.todo.next(x, h);
            return t;
        }
        bool meter(int i) {
            if (p.rangos[i].second - low > p.ancho)
                return false;
            int s = states.size();
            add(p.raices[i]);
            for (int j = s; j < (int)states.size() && int(states.size()) <= N; j++)
                for (int h = 0; h < 3; h++)
                    add(next(states[j], h));
            if (int(states.size()) + (i + 1 - l) > N) {
                while (int(states.size()) > s) {
                    ids.erase(states.back());
                    states.pop_back();
                }
                return false;
            }
            high = p.rangos[i].second;
            r = i + 1;
            return true;
        }
        void emitir(int k) {
            int K = r - l, bank = p.id(low) / N, other = high == low ? bank : p.id(high - 1) / N;
            assert(other == bank || other == bank + 1);
            V flags(N, 0);
            for (int i = low; i < high; i++)
                if (p.id(i) / N == bank)
                    flags[p.id(i) % N] = 1;
            Salida f(p.stem + "-s" + to_string(k) + ".sec");
            f.word(other);
            f.raw(pack(flags, 1));
            f.word(bank);
            f.word(K);
            f.raw(primeros(p.B));
            V xyz[3], src[3], sig[3];
            for (int i = 0; i < N; i++) {
                T t = i < K ? p.raices[i + l] : states[i - K < int(states.size()) ? i - K : 0];
                assert((t[0] | t[1] | t[2]) & 1);
                for (int j = 0; j < 3; j++) {
                    int d = t[j] / 2, slot = d % N;
                    assert(d / N == (slot < p.B ? 0 : (flags[slot] ? bank : other)));
                    xyz[j].push_back(t[j]);
                    src[j].push_back(slot);
                    sig[j].push_back(K + ids.at(next(t, j)));
                }
            }
            for (auto &z : xyz)
                f.raw(pack(z, 28));
            for (auto &z : xyz) {
                VT ids;
                ids.reserve(N);
                for (int x : z)
                    ids.push_back(p.todo.d[x / 2]);
                f.raw(packT(ids, 28));
            }
            for (auto &z : src)
                putroute(f, z, 112);
            for (auto &z : sig)
                putroute(f, z, 84);
            for (auto &z : xyz)
                f.raw(serie(z, K));
            cerr << "seccion " << k << " range " << l << ".." << r << " cierre " << states.size()
                 << " t " << clock() / 1.e6 << " bank " << bank << "," << other << "\n";
            p.plan << "s " << k << " " << l << " " << r << "\n";
        }
    };
    void secciones() {
        int i = 0, k = 0;
        while (i < (int)raices.size()) {
            Grupo g(*this, i);
            while (i < (int)raices.size() && g.meter(i))
                i++;
            if (g.r <= g.l)
                throw runtime_error("La seccion no cabe");
            g.emitir(++k);
        }
    }
    void maestro() {
        Salida f(stem + ".mundo");
        f.word(M);
        f.word(28);
        f.word(todo.d.size() / N);
        for (int b = 0; b < (int)todo.d.size() / N; b++) {
            if (b > 0 && b < fase) {
                ifstream a(stem + "-" + to_string(b) + ".extra", ios::binary);
                assert(a);
                f.f << a.rdbuf();
            } else {
                auto t = todo.d.begin() + b * N;
                VT v(t, t + N);
                f.raw(packT(v, 28));
            }
        }
        Caja c(p.g, M, 1, B);
        for (int i = 0; i < 2; i++) {
            Tri g(p.g);
            auto &v = i == 0 ? p.deduks : p.unionPegadas;
            for (auto t : v)
                g.add(t, true);
            g.cerrar(N);
            Salida y(stem + (i ? "-unir.serie" : "-fin.serie"));
            g.sale(y, c, v.size());
        }
        Salida s(stem + "-fin.esp");
        p.reflejo.escribir(s, c);
        plan << "t " << p.odd << " " << p.last << " " << p.espejo << " " << p.breves.size() << " "
             << p.largos.size() << " " << p.ids.size() << " " << p.limite << "\n";
        plan.close();
        if (rename((stem + ".tabla.tmp").c_str(), (stem + ".tabla").c_str()))
            throw runtime_error("archivo");
    }
};
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    Superior s(argv[1], argv[2], argv[3]);
    s.primarias();
    s.restas();
    s.secciones();
    s.maestro();
}
