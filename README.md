# Packing tetrahedra on sixteen vertices

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Certificates](data) · [Integer checker](ci/check.py) · [Verification workflow](https://github.com/Javilop/erdos-719-sixteen-vertices/actions/workflows/verify.yml)

For a system of $h$ distinct triples on sixteen vertices, let $m$ be the maximum number of tetrahedra sharing no triple. A tetrahedron contains the four triples on a set of four points. We prove

$$h-3m\le\mathrm{ex}_3(16,K^{(3)}_4),\qquad 25m\ge 13h-4787.$$

The first inequality settles the sixteen-vertex case in rank three of [Erdős Problem 719](https://www.erdosproblems.com/719). This is a partial result on the general problem. The second gives **31 edge-disjoint tetrahedra from any 426 triples**. It is independent of the earlier cases.

## How to verify

Use Python 3.10 or later from the repository root. No third-party libraries or solver are required.

```sh
python3 -B ci/check.py
python3 -B ci/identities.py
python3 -B ci/negative.py
```

- The [checker](ci/check.py) reads the integer coefficients from the six JSON files, enumerates every local type in Section 5, recomputes all minima, verifies the signs of the spread coefficients and checks the strict inequalities. It uses no floating-point arithmetic. The expected output is in [counts.txt](counts.txt).
- The [identity tests](ci/identities.py) check the cyclic example, the binary Steiner system and the double counts on thirteen example families. These tests complement the general proof in the paper.
- The [negative controls](ci/negative.py) exercise each certificate once unchanged and six times after deliberate corruption. All 36 alterations must fail.
- The [workflow](.github/workflows/verify.yml) also checks [file digests](SHA256SUMS). The mathematical part of this proof is written, with the finite inequalities certified by exact enumeration in Python.

## Which results enter the argument

Section 2 proves the weighted packing lemma for any family of four-sets on sixteen points. [dense.json](data/dense.json) uses the lemma with all vertices unmarked and no degree constraints beyond the trivial ones. This proves Theorem 2.

For Theorem 1 the other five certificates correspond to the possible numbers of vertices lying in tetrahedra in a smallest counterexample. Section 3 uses the following results.

- [Theorem 1 on fifteen vertices](https://github.com/Javilop/erdos-719-fifteen-vertices/blob/36993ded89a838093819bf0cd96f5cddb461e41f/paper.pdf) bounds the decomposition cost after deleting a vertex and a packing in its link. [Verification record](https://github.com/Javilop/erdos-719-fifteen-vertices/actions/runs/50202893304).
- [Theorem 1 on nine packed triples](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) bounds the pair cover of any triple family of pair-disjoint packing number at most nine. [Verification record](https://github.com/Javilop/erdos-719-link-covers/actions/runs/50181211500).

These papers specify their computational inputs and the scope of their Lean reductions. The workflow here checks the six new certificates. The link argument builds on [C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md).

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, proof development, coding, testing and writing. The paper, original exposition and data are [CC BY 4.0](LICENSE-DATA). The original verification code is [MIT](LICENSE). See [sources and dependencies](THIRD-PARTY-NOTICES.md).
