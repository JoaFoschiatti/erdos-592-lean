// Numerical cross-check of the short-coordination criterion.
// Compile with C++17. No data files or external libraries are needed.
// The first method searches physical actions directly up to cost three.
// The second applies the two tests and constructs the requested actions.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Action = pair<int, int>;
using Block = vector<Action>;
using Counts = array<int, 3>;
constexpr int pairsOfActors[3][2] = {{0,1}, {0,2}, {1,2}};

static void require(bool p) {
    if (!p) throw runtime_error("invalid physical trace or table index");
}

// A state records the number of runs opened in each pair, the pairs that
// have already attained their current maximum, and the last physical actor.
// A zero on the padded tape denotes a free position.
struct Search {
    static constexpr int M = 40;
    int n = 0, height = 0, bound = 0;
    uint64_t epoch = 0;
    array<int, M> tape{};
    vector<uint64_t> seen = vector<uint64_t>(M*M*M*8*4);

    bool visit(Counts p, int paid, int last, int cost) {
        if (cost > bound) return false;
        if (p == Counts{n,n,n} && paid == 7) return true;
        int key = ((((p[0]*M + p[1])*M + p[2])*8 + paid)*4 + last);
        // A failed search with at least this much budget subsumes this one.
        uint64_t mark = 16*epoch + (bound + 1 - cost);
        if (seen[key] >= mark) return false;
        seen[key] = mark;

        for (int a = 0; a < 3; ++a) {
            if (a == last) continue;
            Counts q = p;
            int starts = 0, keep = paid, cap = height;
            bool valid = true;
            for (int j = 0; j < 3; ++j) {
                if (j == 2-a) continue;  // the pair missing a
                int i = p[j];
                if (!i || pairsOfActors[j][(i-1)%2] != a) {
                    if (i == n || pairsOfActors[j][i%2] != a || (i && !(paid & (1<<j)))) {
                        valid = false;
                        break;
                    }
                    ++q[j];
                    ++starts;
                    keep &= ~(1<<j);
                }
                int r = tape[q[j]-1];
                if (r) cap = min(cap, r);
            }
            if (!valid) continue;
            require(starts == 1 || starts == 2);
            for (int h = cap; h >= 1; --h) {
                int next = keep;
                for (int j = 0; j < 3; ++j) {
                    if (j == 2-a) continue;
                    int r = tape[q[j]-1];
                    if (!r || r == h) next |= 1<<j;
                }
                if (visit(q, next, a, cost + starts - 1)) return true;
            }
        }
        return false;
    }

    int test(const string& word) {
        string t = "00" + word + "00";
        n = int(t.size());
        require(n < M);
        height = 0;
        for (int j = 0; j < n; ++j) {
            tape[j] = t[j]-'0';
            height = max(height, tape[j]);
        }
        // Total run starts minus physical length is cost plus three.
        for (bound = 3; bound <= 6; ++bound) {
            ++epoch;
            if (visit({0,0,0}, 0, 3, 0)) return bound - 3;
        }
        return 4;  // any higher cost, including no solution
    }
};

// Check the constructed list from its definition, by independent projections.
static void verify(const string& w, const Block& actions, int cost) {
    require(3*int(w.size()+4) - int(actions.size()) - 3 == cost);
    int maxH = *max_element(w.begin(), w.end())-'0';
    int last = 3;
    for (auto [a,h] : actions) {
        require(0 <= a && a < 3 && h >= 1 && h <= maxH && a != last);
        last = a;
    }
    for (const auto& pair : pairsOfActors) {
        Block t;
        for (auto [a,h] : actions) {
            if (a != pair[0] && a != pair[1]) continue;
            if (t.empty() || t.back().first != a) t.emplace_back(a,h);
            else t.back().second = max(t.back().second,h);
        }
        require(t.size() == w.size()+4);
        for (size_t i = 0; i < t.size(); ++i) {
            require(t[i].first == pair[i%2]);
            if (i >= 2 && i+2 < t.size()) require(t[i].second == w[i-2]-'0');
        }
    }
}

static int criterion(const string& word) {
    int n = int(word.size()+1)/2;
    for (int cost : {2,3}) for (bool reversed : {false,true}) {
        string w = word;
        if (reversed) reverse(w.begin(), w.end());
        vector<int> x(n+2), y(n+1);
        for (int j = 1; j <= n; ++j) x[j] = w[2*j-2]-'0';
        for (int j = 1; j < n; ++j) y[j] = w[2*j-1]-'0';
        int H = *max_element(x.begin(), x.end());
        string t = "00"+w+"00";
        auto interval = [&](int i, int j) {
            Block out;
            for (int k = i; k <= j; ++k) out.emplace_back(k%2, max(1,t[k]-'0'));
            return out;
        };
        auto finish = [&](const vector<Block>& blocks) {
            int a = -1, b = -1;
            Block result;
            for (const Block& u : blocks) {
                if (a >= 0) {
                    require(!y.at(a) || !y.at(b));
                    result.emplace_back(2, max({1,y[a],y[b]}));
                }
                if (u.size() > 1 || u.front().first == 0) ++a;
                if (u.size() > 1 || u.front().first == 1) ++b;
                result.insert(result.end(), u.begin(), u.end());
            }
            require(a == n+1 && b == n+1);
            if (reversed) reverse(result.begin(), result.end());
            verify(word, result, cost);
        };
        if (cost == 2) {
            for (int i = 1; i <= n; ++i) if (x[i] == H && (!y[i] || y[i] >= H)) {
                vector<Block> blocks{interval(0,2*i)};
                for (int a : {0,1}) for (int j = 1; j <= n; ++j)
                    blocks.push_back({{a,x[j]}});
                blocks.push_back(interval(2*i+1,2*n+2));
                finish(blocks);
                return 2;
            }
        } else {
            for (int j = 1; j <= n; ++j) if (x[j] == H) {
                for (int i = j-1; i >= 0; --i) {
                    if (!y[i] || y[i] >= H) {
                        vector<Block> blocks{interval(0,2*i+1)};
                        for (int k = 1; k < n; ++k) blocks.push_back({{1,x[k]}});
                        Block middle = interval(2*i+1,2*j);
                        middle.front().second = x[n];
                        middle.back().second = x[1];
                        blocks.push_back(middle);
                        for (int k = 2; k <= n; ++k) blocks.push_back({{0,x[k]}});
                        blocks.push_back(interval(2*j,2*n+2));
                        finish(blocks);
                        return 3;
                    }
                    if (x[i] > x[1] || y[i] > x[n]) break;
                }
            }
        }
    }
    return 4;
}

int main() {
    Search oracle;
    int total = 0;
    array<int,5> count{};
    auto test = [&](const string& w) {
        int claim = criterion(w);
        if (claim != oracle.test(w)) throw runtime_error("disagreement on "+w);
        ++count[claim];
        ++total;
    };
    for (auto [h,n] : vector<Action>{{2,13}, {3,11}, {4,9}, {5,7}}) {
        int before = total;
        for (int k = 1; k <= n; k += 2) {
            string word(k,'1');
            while (true) {
                test(word);
                int i = 0;
                while (i < k && word[i] == char('0'+h)) word[i++] = '1';
                if (i == k) break;
                ++word[i];
            }
        }
        cout << "Alphabet " << h << ", odd lengths through " << n
             << ", tests " << total-before << endl;
    }
    mt19937 rng(120710);
    for (int j = 0; j < 5000; ++j) {
        int n = 1+2*(rng()%17);
        int h = 3+rng()%7;
        string word(n,'1');
        for (char& c : word) c = char('1'+rng()%h);
        test(word);
    }
    cout << "Total including 5000 seeded tests " << total << '\n'
         << "Minimum 2 in " << count[2] << " tests, minimum 3 in " << count[3]
         << ", no solution of cost at most 3 in " << count[4] << ".\n";
}
