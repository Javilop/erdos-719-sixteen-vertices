# Sources and scope

The article cites Erdős's original formulation of the question of Erdős and Sauer, the link reduction of C. Davis and contributors, the rank-three result on fifteen points and the bound on covers of triples with packing number at most nine. See the [README](README.md) for links to fixed revisions.

The binary Steiner quadruple system used in Section 2 and the cyclic lower bound in Section 3 are classical constructions. The point labels, block tests, local score calculations and checks are implemented here directly.

The integer multipliers were found with the HiGHS linear programming solver through SciPy. The proof checker has no solver dependency. The arithmetic scripts use the Python standard library.

The Lean source is adapted from [the previous project](https://github.com/Javilop/erdos-719-fifteen-vertices/tree/36993ded89a838093819bf0cd96f5cddb461e41f/formal). The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
