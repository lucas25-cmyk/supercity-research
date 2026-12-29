#define SINGLE_CONTACT
#include "tens.cpp"
int main(int argc, char **argv) {
  ifstream f("raw", ios::binary);
  U n;
  f.read((char *)&n, 4);
  vector<Gate> C(n + 1);
  f.read((char *)C.data(), (n + 1) * sizeof(Gate));
  U lim = 0;
  map<U, vector<pair<U, int>>> plan;
  array<U, 4> w;
  long total = 0;
  int cnt[20] = {}, m = 0;
  ifstream in(argv[1], ios::binary);
  while (in.read((char *)&w, 16)) {
    auto [s, h, r, a] = w;
    auto &v = plan[s];
    if (v.empty() || v.back().first != h)
      v.push_back({h, r});
    else
      v.back().second = max<int>(v.back().second, r);
    ++total;
    int i = __builtin_popcount(s), j = __builtin_popcount(h);
    cnt[i]++;
    lim = max(lim, U((i - j) * (i - j - 1) / 2 + j * (j - 1) / 2 + r * j));
  }
  cerr << total << "  " << plan.size() << "  cap " << lim << endl;
  for (int i = 0; i < 20; i++)
    if (cnt[i])
      cerr << i << " " << cnt[i] << endl;
  assert(total > 0);
  Test(project(C, n, lim, true)).run(plan);
  in.clear();
  in.seekg(0);
  while (in.read((char *)&w, 16)) {
    auto [s, h, r, a] = w;
    for (auto [g, d] : plan[s])
      if (h == g && d <= r) {
        cout << a << " " << (~(a | s) | h) << " " << s << " " << h << " " << r
             << " " << d << "\n";
        m++;
      }
  }
  cerr << "passed " << m << endl;
  return m ? 1 : 0;
}
