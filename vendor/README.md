# Four modules of PaperLib

The four Lean files in [`PaperLib`](PaperLib) are copied, unchanged, from the library PaperLib of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), at commit
[`73c76b4`](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86).
PaperLib is by Google DeepMind, under Apache 2.0, and its [license file](PaperLib/LICENSE) is copied
with it. The statement of Theorem 1.1 uses the directed multigraphs of
`PaperLib/Combinatorics/MatrixTree/Directed.lean` (`DirectedMultigraph`). The other three files are
the modules of PaperLib that this one imports.

The proof uses no other module of PaperLib. The whole library has more than 85,000 Lean files, which
import more than 16,000 modules of the library TauCeti. These four files need 56 of them. The
[Palomar](https://github.com/PalomarRegistry/PalomarSubmission) registry builds from source every
module of TauCeti that a file of the other packages imports, so the copy keeps that build small.

[`PaperLib/lakefile.toml`](PaperLib/lakefile.toml) has the options and the requirements of the upstream
lakefile, and declares only the library `PaperLib`. The checksums of the copied files:

| File | SHA-256 |
| --- | --- |
| `PaperLib/Combinatorics/MatrixTree/Directed.lean` | `278b1893a57a609d968c48635922bf4067e51ccfdb3230aafccfecf67e90ded5` |
| `PaperLib/Combinatorics/Graph/Bipartite.lean` | `906318a21efd4f5243fab9613e7204035b01335d7631e1b8ba464bfeff9295cf` |
| `PaperLib/Combinatorics/Graph/Degree.lean` | `d00ec6589746bc59dac45dd1526c895eee0c71b9534ef8ed8fefee747d2bd6d6` |
| `PaperLib/Combinatorics/Graph/Tree.lean` | `02c7cdc7deec1af04d07f23b9db68d53edd90a9732fa7f7f047d795d04d7b765` |
