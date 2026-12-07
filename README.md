# Waiting and smoothing of Muskat corners

This repository contains a Lean 4 formalization of the main results of the paper *Waiting and smoothing of Muskat corners* by Kevin Buck, Javier Gómez-Serrano, Lukas Liehr, Ben Pineau and Mitchell A. Taylor. The results concern corners of the fluid interface in the two-dimensional Muskat problem. For one fluid below vacuum, the initial pressure determines whether a corner waits or smooths immediately. For two fluids, no corner persists over a time interval.

## Formalized statements

The numbers refer to [Results/results.pdf](Results/results.pdf).

| Statement | Result | Lean proof |
| --- | --- | --- |
| Theorem 1.2 | Finite pressure accumulation gives a positive waiting time and nondifferentiability before release. Infinite pressure accumulation gives immediate release and analyticity on one fixed neighborhood at every positive time. | [`pressure_criterion`](Solution.lean#L37) |
| Corollary 1.3 | An opening larger than $\pi/2$ gives immediate release and analyticity on one fixed neighborhood at every positive time. | [`obtuse_corner_smooths`](Solution.lean#L50) |
| Theorem 1.4 | At every point of the initial graph, the release time is the infimum of $Q(\Sigma)/P(\Sigma)$ over all test regions $\Sigma$. | [`exact_initial_data_release_time`](Solution.lean#L65) |
| Lemma 1.5 | Every point of the initial graph has a pressure coordinate, which is the conformal map used in Theorem 1.6. | [`pressure_coordinate_exists`](Solution.lean#L80) |
| Theorem 1.6 | At a waiting corner, the load factor is finite before the release time and diverges at the release time. It controls the integrated and the instantaneous pressure below the corner. The pressure accumulation also diverges at the release time. | [`pressure_amplification_up_to_release`](Solution.lean#L96) |
| Theorem 1.7 | The initial side slopes persist uniformly up to each time before the release time. At the release time, the opening is supplementary to the initial opening and the bisector is preserved. After release, the graph is analytic at the former corner. | [`tangent_rigidity_and_last_contact_angle`](Solution.lean#L133) |
| Theorem 2.2 | The set of corner times is meagre and the corner-free times are dense. With equal viscosities, the corners form a countable subset of spacetime. | [`exclusion_of_persistent_two_fluid_corners`](Solution.lean#L152) |

The one-fluid statements hold for every flow in the sense of Definition 1.1, which is the Lean structure [`OneFluid`](Challenge.lean#L105). The two-fluid statement holds for every flow in the sense of Definition 2.1, which is the Lean structure [`TwoFluid`](Challenge.lean#L319). The existence of such flows is not part of the formalization.

## Relation to the paper

The statements follow the paper with the following differences.

- **Flows.** The paper works with the one-fluid solution constructed by Alazard and Koch. The formalization takes the characterization of this solution by an obstacle problem as the definition of a one-fluid flow, which is Definition 1.1, and does not prove that such a flow exists. In the same way, the two-fluid statement concerns the flows of Definition 2.1.
- **Theorem 1.2.** The paper states the analyticity for the physical height $h(t,\cdot)$. The Lean statement uses the height $f(t,\cdot)=h(t,\cdot)+t$ in the falling frame, which differs from $h(t,\cdot)$ by a constant.
- **Theorem 1.4.** In Lean, a test region carries its two Dirichlet solutions, and the infimum is taken over the test regions with $P(\Sigma)>0$.
- **Theorem 1.7.** The Lean statement asserts in addition that the derivative exists at every point near the corner on both sides.
- **Theorem 2.2.** The Lean statement asserts in addition that the corner-free times are dense.

## How the formalization was produced

The Lean code was written by AI agents under the direction of the authors, and [formalization.yaml](formalization.yaml) lists the agents and their parts. The authors compared the definitions and the statements of [Challenge.lean](Challenge.lean) with the paper. They did not read the Lean proofs line by line. The correctness of the proofs rests on the Lean kernel and on Comparator.

## Repository layout

| Path | Contents |
| --- | --- |
| [Results](Results) | The summary of the formalized statements. |
| [Challenge.lean](Challenge.lean) | The statements in Lean, without proofs. The file imports only Mathlib, contains every definition needed to read the statements, and opens with a short guide to the Lean notation. |
| [Solution.lean](Solution.lean) | The same statements with their proofs. |
| [LeanCode/Muskat/Definitions.lean](LeanCode/Muskat/Definitions.lean) | The definitions of the Challenge, in the form used by the proofs. |
| [LeanCode/Muskat/Analysis](LeanCode/Muskat/Analysis) | Shared results in harmonic analysis, potential theory and planar geometry. |
| [LeanCode/Muskat/One](LeanCode/Muskat/One) | The one-fluid evolution, release tests, pressure estimates and tangent limits. |
| [LeanCode/Muskat/Two](LeanCode/Muskat/Two) | The two-fluid transmission problem and the proofs for equal and unequal viscosities. |
| [comparator.json](comparator.json) | The Challenge and Solution modules and the seven statements, in the format of the Comparator tool. |
| [formalization.yaml](formalization.yaml) | The metadata of the formalization for the Palomar registry. |
| [LICENSE](LICENSE), [NOTICE](NOTICE) | The licence of the repository and the notices for adapted code. |

## Building

The project uses Lean 4.35.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. With Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake comparator
```

The build of `Solution` prints the axioms of each of the seven statements. In every case these are `propext`, `Classical.choice` and `Quot.sound`. The last command checks `Solution.lean` against `Challenge.lean` with Comparator and needs the directory `$(lean --print-prefix)/bin` on the `PATH`.

## Source credits

The Riemann mapping argument in [RiemannMapping.lean](LeanCode/Muskat/Analysis/RiemannMapping.lean) and [DiscShift.lean](LeanCode/Muskat/Analysis/DiscShift.lean) adapts work by Yury Kudryashov from a [Mathlib pull request](https://github.com/leanprover-community/mathlib4/pull/33505). The winding number construction in [Winding.lean](LeanCode/Muskat/Analysis/Winding.lean) adapts the logarithm lifts and the perturbation lemma of Will (Ziang) Li from [NoWanderingDomains](https://github.com/will1491/no-wandering-domains/blob/0a6497b0cc9ed39a6a705bf013449635894b56d0/NoWanderingDomains/Analysis/Winding/Basic.lean). Both works are licensed under the Apache License 2.0, and [NOTICE](NOTICE) lists the adapted files.

## Licence

This repository is licensed under the Apache License 2.0, see [LICENSE](LICENSE).
