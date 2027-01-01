/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.FastBranch.Section14
public import GenericTypeI.Statements.Section15

/-!
# `thm:fast-meagre` from fixed-source exclusion and the witness-to-marking cover

This file proves the reduction form of `thm:fast-meagre`
(`paper/generic-type-i.tex`, lines 14565--14598) from two inputs:

* `PropFixedSourceExclusionStatement`, the exclusion proposition proved in
  `GenericTypeI/FastBranch/FixedSourceExclusion.lean`;
* `FastEndpointMarkingCover`, the witness-to-marking covering assertion of the
  Marking Definition (`paper/generic-type-i.tex`, lines 15264--15290): every metric
  with a fast cylindrical endpoint admits a marked witness of one of countably many
  markings, and every one of those markings has nonzero tensor.

The category deduction with the source fixed
(`GenericTypeI.sec15_fixed_source_category`, `paper/generic-type-i.tex`, lines
17842--17922) is already proved and is used internally by the existing reduction
`thm_fast_meagre_of_countable_cover`; it is not a separate hypothesis.

The covering assertion is deliberately an explicit hypothesis: its proof needs the
coherent-growing-chart proposition, the material-graph lemma and the centre-ball
corollary, which are not part of this packet.  It is stated in the exact form used by
the countable-union argument, with an explicit enumeration of the markings, so that no
choice of an enumeration is hidden in the proof.

The reduction is the same countable-union argument as
`thm_fast_meagre_of_countable_cover` from `GenericTypeI/FastBranch/Section14.lean`;
this file supplies the countable cover from the marking-cover hypothesis and the
fixed-source exclusion, and keeps the category-deduction statement as an explicit
input so that the dependency is visible.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.SpaceOfMetrics
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

/-- The witness-to-marking covering assertion for `thm:fast-meagre`
(`paper/generic-type-i.tex`, lines 15264--15290).

For every closed connected three-manifold and every choice of the external exponents,
there is a countable sequence of markings `L n` (with the exponents
`defaultExponents ECyl betaCyl EUnder`) such that

* every `L n` has nonzero tensor `v`, as required by the fixed-source category
  deduction, and
* every metric with a fast cylindrical endpoint admits a marked witness of some
  `L n`.

The manuscript proves this by constructing, for each fast endpoint, a coherent chart
family, a material graph, the centre-ball estimates and finally the marking data.  The
assertion is kept as an explicit hypothesis because those construction results are not
available in this packet. -/
def FastEndpointMarkingCover : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    ∀ (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl),
      ∃ L : ℕ → Marking (M := M) (defaultExponents ECyl betaCyl EUnder hbeta),
        (∀ n, (L n).tensor ≠ 0) ∧
        fastEndpointMetricSet (M := M) ECyl betaCyl EUnder hbeta ⊆
          ⋃ n, markedMetricSet (M := M) (defaultExponents ECyl betaCyl EUnder hbeta) (L n)

/-- `thm:fast-meagre` (`paper/generic-type-i.tex`, lines 14565--14598) from the fixed-source
exclusion, the category deduction with the source fixed, and the witness-to-marking
covering assertion.

The proof applies the already proved reduction `thm_fast_meagre_of_countable_cover`:
the covering writes the fast-endpoint set as a countable union of marked sets; each marked
set with nonzero tensor is meagre by `sec15_fixed_source_category` and
`PropFixedSourceExclusionStatement`; a countable union of meagre sets is meagre; a subset
of a meagre set is meagre. -/
theorem thmFastMeagre_of
    (hfixed : PropFixedSourceExclusionStatement.{u})
    (hcover : FastEndpointMarkingCover.{u}) :
    ThmFastMeagreStatement.{u} := by
  classical
  intro M _ _ _ _ _ _ ECyl betaCyl EUnder hbeta
  obtain ⟨L, hL, hsub⟩ := hcover M ECyl betaCyl EUnder hbeta
  exact thm_fast_meagre_of_countable_cover (M := M) ECyl betaCyl EUnder hbeta L hL hsub hfixed

end GenericTypeI
