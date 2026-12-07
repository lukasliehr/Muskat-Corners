# Waiting and smoothing of Muskat corners

This repository contains a Lean 4 formalization of the main results of the paper *Waiting and smoothing of Muskat corners* by Kevin Buck, Javier Gómez-Serrano, Lukas Liehr, Ben Pineau and Mitchell Taylor, which is in preparation. The results concern corners of the fluid interface in the two-dimensional Muskat problem. For one fluid below vacuum, the initial pressure determines whether a corner waits or smooths immediately. For two fluids, no corner persists over a time interval.

## Where to start

| File | Purpose |
| --- | --- |
| [Results/results.pdf](Results/results.pdf) | The formalized definitions and theorems in ordinary mathematical notation. No knowledge of Lean is needed. |
| [Showcase.lean](Showcase.lean) | The same statements in Lean. The file imports only Mathlib, contains every definition needed to read the statements, and opens with a short guide to the Lean notation. Its seven `sorry` placeholders are intentional. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same seven statements with their proofs. |

## The folder Results

The folder [Results](Results) contains the single file [results.pdf](Results/results.pdf). Its purpose is to state exactly what has been formalized, for readers who are not familiar with Lean. Every definition and theorem in this file carries the name of the corresponding Lean declaration in [Showcase.lean](Showcase.lean), so each statement can be compared with its formal counterpart.

## Formalized statements

The numbers refer to [Results/results.pdf](Results/results.pdf).

| Statement | Result | Lean proof |
| --- | --- | --- |
| Theorem 1.1 | Finite pressure accumulation gives a positive waiting time and nondifferentiability before release. Infinite pressure accumulation gives immediate release and analyticity on one fixed neighborhood at every positive time. | [`pressure_criterion`](Showcase_WithProofs.lean#L41) |
| Corollary 1.2 | An opening larger than $\pi/2$ gives immediate release and analyticity on one fixed neighborhood at every positive time. | [`obtuse_corner_smooths`](Showcase_WithProofs.lean#L54) |
| Theorem 1.3 | At every point of the initial graph, the release time is the infimum of $Q(\Sigma)/P(\Sigma)$ over all test regions $\Sigma$. | [`exact_initial_data_release_time`](Showcase_WithProofs.lean#L69) |
| Lemma 1.4 | Every point of the initial graph has a pressure coordinate, which is the conformal map used in Theorem 1.5. | [`pressure_coordinate_exists`](Showcase_WithProofs.lean#L84) |
| Theorem 1.5 | At a waiting corner, the load factor is finite before the release time and diverges at the release time. It controls the integrated and the instantaneous pressure below the corner. The pressure accumulation also diverges at the release time. | [`pressure_amplification_up_to_release`](Showcase_WithProofs.lean#L100) |
| Theorem 1.6 | The initial side slopes persist uniformly up to each time before the release time. At the release time, the opening is supplementary to the initial opening and the bisector is preserved. After release, the graph is analytic at the former corner. | [`tangent_rigidity_and_last_contact_angle`](Showcase_WithProofs.lean#L137) |
| Theorem 2.2 | The set of corner times is meagre and the corner-free times are dense. With equal viscosities, the corners form a countable subset of spacetime. | [`exclusion_of_persistent_two_fluid_corners`](Showcase_WithProofs.lean#L156) |

The one-fluid statements hold for every flow in the sense of Definition 1.1, which is the Lean structure [`OneFluid`](Showcase.lean#L93). The two-fluid statement holds for every flow in the sense of Definition 2.1, which is the Lean structure [`TwoFluid`](Showcase.lean#L307). The existence of such flows is not part of the formalization.

## Repository layout

| Path | Contents |
| --- | --- |
| [Results](Results) | The summary of the formalized statements. |
| [Showcase.lean](Showcase.lean) | The statements in Lean, without proofs. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The statements with their proofs. |
| [LeanCode/Muskat/Definitions.lean](LeanCode/Muskat/Definitions.lean) | The definitions of the showcase, in the form used by the proofs. |
| [LeanCode/Muskat/Analysis](LeanCode/Muskat/Analysis) | Shared results in harmonic analysis, potential theory and planar geometry. |
| [LeanCode/Muskat/One](LeanCode/Muskat/One) | The one-fluid evolution, release tests, pressure estimates and tangent limits. |
| [LeanCode/Muskat/Two](LeanCode/Muskat/Two) | The two-fluid transmission problem and the proofs for equal and unequal viscosities. |
| [comparator.json](comparator.json) | The two showcase modules and the seven statements, in the format of the Comparator tool. |

## Building

The project uses Lean 4.32.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. With Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The build of `Showcase_WithProofs` prints the axioms of each of the seven statements. In every case these are `propext`, `Classical.choice` and `Quot.sound`.

## Source credits

The Riemann mapping argument in [RiemannMapping.lean](LeanCode/Muskat/Analysis/RiemannMapping.lean) and [DiscShift.lean](LeanCode/Muskat/Analysis/DiscShift.lean) adapts work by Yury Kudryashov from a [Mathlib pull request](https://github.com/leanprover-community/mathlib4/pull/33505). The winding number construction in [Winding.lean](LeanCode/Muskat/Analysis/Winding.lean) adapts the logarithm lifts and the perturbation lemma of Will (Ziang) Li from [NoWanderingDomains](https://github.com/will1491/no-wandering-domains/blob/0a6497b0cc9ed39a6a705bf013449635894b56d0/NoWanderingDomains/Analysis/Winding/Basic.lean). Both works are licensed under the Apache License 2.0, and their license files are reproduced in [THIRD_PARTY_LICENSE.txt](THIRD_PARTY_LICENSE.txt).
