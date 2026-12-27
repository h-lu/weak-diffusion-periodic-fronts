# Reproducing the manuscript and inspecting the interval certificate

The paper's Appendix A states the interval routines and their role in Proposition 7.4. The manuscript uses LaTeX with AMS classes, geometry, Latin Modern fonts, mathtools, microtype, PGF/TikZ, hyperref, and bookmark. To compile on a compatible TeX installation:

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

Exact PDF bytes depend on the TeX and font versions; the distributed PDF is the frozen reviewed artifact.

The binary and dyadic C++ interval programs are in `scripts/shift_enclosures.cpp` and `scripts/shift_dyadic.cpp`. The optional full replay uses Python 3, a C++20 compiler with signed 128-bit integer support, and python-flint. The independent area-table replay uses exact integer/rational arithmetic.

```bash
sha256sum -c RELEASE.sha256
python3 -B scripts/replay_area.py --saved
python3 -B scripts/displaced_certificate.py
```

Compare the resulting records with `evidence/area.txt` and `notes/displaced-certificate.txt`. For a full finite-cover rerun (computationally expensive), run:

```bash
python3 -B scripts/verify_shift.py
```

The original full-cover records are preserved in `notes/shift-enclosures.txt`, `notes/shift-dyadic.txt`, and `checks/shift.txt`. The dyadic global preamble was corrected independently; the unchanged cover records were authenticated rather than rerun wholesale during the final revision. The independent final review checked 1,537 binary and 2,305 dyadic area rows, all 773 outer slabs and reference brackets, and 16 complete internal slab samples. See Appendix A for the mathematical coverage and exact directed arithmetic. This release contains the scientific material rather than internal review administration.

For source-literature versions see `notes/sources.md`. Third-party dependencies retain their original licenses (TeX Live and its packages; GCC; Python; python-flint and its dependencies).
