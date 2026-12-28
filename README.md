# Packing tetrahedra on sixteen vertices

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Certificates](data) · [Integer checker](ci/check.py) · [Lean proofs](formal/Bridge.lean) · [Verification workflow](https://github.com/Javilop/erdos-719-sixteen-vertices/actions/workflows/verify.yml)

For a system of $h$ distinct triples on sixteen vertices, let $m$ be the maximum number of tetrahedra sharing no triple. A tetrahedron contains the four triples on a set of four points. We prove

$$h-3m\le\mathrm{ex}_3(16,K^{(3)}_4),\qquad 25m\ge 13h-4787.$$

The first inequality settles the sixteen-vertex case in rank three of [Erdős Problem 719](https://www.erdosproblems.com/719). This is a partial result on the general problem. The second gives **31 edge-disjoint tetrahedra from any 426 triples**. It is independent of the earlier cases.

[Joint Lean proof for the 14-, 15- and 16-point cases](SHARED-INPUTS.md). The earlier link table follows from the deletion table. The other finite hypotheses are explicit.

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
- The [workflow](.github/workflows/verify.yml) also checks [file digests](SHA256SUMS). The arithmetic and Lean jobs check the same six new certificates independently.

## Decomposition without the four finite premises

On **16 points**, the decomposition in #719 holds as soon as the triple family has at least **425 triples** or admits **30 tetrahedra with no common triple between any two**. See [dense_decomposition_sixteen](formal/Bridge.lean#L166-L179) and the [review guide](REVIEW-g5y72m.md). This is a consequence of the existing packing inequality. The full range still uses the four finite hypotheses.

## Which results enter the argument

Section 2 proves the weighted packing lemma for any family of four-sets on sixteen points. [dense.json](data/dense.json) uses the lemma with all vertices unmarked and no degree constraints beyond the trivial ones. This proves Theorem 2.

For Theorem 1 the other five certificates correspond to the possible numbers of vertices lying in tetrahedra in a smallest counterexample. Section 3 uses the following results.

- [Theorem 1 on fifteen vertices](https://github.com/Javilop/erdos-719-fifteen-vertices/blob/36993ded89a838093819bf0cd96f5cddb461e41f/paper.pdf) bounds the decomposition cost after deleting a vertex and a packing in its link. [Verification record](https://github.com/Javilop/erdos-719-fifteen-vertices/actions/runs/50202893304).
- [Theorem 1 on nine packed triples](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) bounds the pair cover of any triple family of pair-disjoint packing number at most nine. [Verification record](https://github.com/Javilop/erdos-719-link-covers/actions/runs/50181211500).

These papers specify their computational inputs and the scope of their Lean reductions. The workflow here checks the six new certificates. The link argument builds on [C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md).

## Lean 4

[Bridge.lean](formal/Bridge.lean) gives three statements that use the same definitions as the pinned Formal Conjectures source. The [comparison script](ci/upstream.py) checks the source hashes, five definitions and the restricted decomposition statement at revision [7f9b65c](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean).

- `Sauer.Links.packing_inequality_sixteen` proves $13h\le 25m+4787$. The proof and its specialization `Sauer.Links.thirty_one_packed` have **no external finite hypotheses**. See [DenseSixteen.lean](formal/DenseSixteen.lean).
- `Sauer.Links.through_sixteen_points` proves the decomposition for every triple system on at most sixteen vertices **given the same four finite inputs** as at order fifteen. [Twenty.lean](formal/Twenty.lean) lists them in `Inputs` as `NineCheck`, `LinkGraphCheck`, `CutGraphCheck` and `DeletionCheck`. Earlier papers and programs supply those checks. They remain explicit hypotheses in Lean.
- [BlockCharge.lean](formal/BlockCharge.lean) proves the weighted packing bound for any family of four-sets on sixteen points. [Totals16.lean](formal/Totals16.lean) proves the global score inequality. [FiveReduce.lean](formal/FiveReduce.lean) transports an arbitrary five-set to a fixed labelled set. [FiveZones.lean](formal/FiveZones.lean) splits its 1,024 patterns into sixteen intervals for kernel evaluation.

Lean checks **all six new certificates**. To avoid half-integers the formal scores are doubled, and each pair of distinct objects in a symmetric term is counted in both orders. The [price translator](ci/prices.py) compares the JSON coefficients with the Lean source. The proofs use the actual Lean terms and bounded calculations checked by the kernel with `decide +kernel`. The translator and the Python minima are outside the formal proof.

Use Lean and Mathlib v4.33.1 with Python, Git and the Lean toolchain installed. Run the following in a fresh checkout. On small machines set `LEAN_NUM_THREADS=1` in the environment first.

```sh
python3 -B ci/prices.py
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > axioms.txt
python3 -B ../ci/upstream.py --axioms axioms.txt
python3 -B ../ci/negative-lean.py
lake env leanchecker --fresh -v Audit
```

The formal workflow builds 272 project modules and checks 1,128 reports of the axioms used against the standard list. It accepts 51 unaltered copies and requires the same proofs to reject 51 edits. These tests check whether the proofs depend on their statements. An edited statement may still have a different proof.

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, proof development, coding, testing and writing. The paper, original exposition and data are [CC BY 4.0](LICENSE-DATA). The original verification code is [MIT](LICENSE). See [sources and dependencies](THIRD-PARTY-NOTICES.md).
