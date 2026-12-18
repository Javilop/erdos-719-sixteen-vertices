# Sources and scope

The article cites Erdős's original formulation of the question of Erdős and Sauer, the link reduction of C. Davis and contributors, the rank-three result on fifteen points and the bound on covers of triples with packing number at most nine. See the [README](README.md) for links to fixed revisions.

The binary Steiner quadruple system used in Section 2 and the cyclic lower bound in Section 3 are classical constructions. The point labels, block tests, local score calculations and checks are implemented here directly.

The integer multipliers were found with the HiGHS linear programming solver through SciPy. The proof checker has no solver dependency. No third-party code or library is distributed with these checks.
