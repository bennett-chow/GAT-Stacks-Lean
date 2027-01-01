/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue

/-! # The whole-sequence principle over countably many tests

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30, which state the smooth convergence along the given
sequence, while the chartwise Theorem 9.21 gives it along a further subsequence of every
subsequence.

* `exists_eventually_tests_of_forall_subseq` (generic, proved): for types `X k`, all nonempty,
  and countably many tests `Q j k : X k → Prop`, if along a further subsequence of every
  subsequence some choice passes every test eventually, then some choice along the whole
  sequence passes every test eventually. *Proof.* For each `n`, eventually some `x ∈ X k`
  passes the tests `j < n` (otherwise the indices where none does form a subsequence, and the
  further subsequence of the hypothesis contradicts it, the finitely many tests `j < n` holding
  jointly eventually). With `n(k)` the largest `n ≤ k` passed at `k` (`Nat.findGreatest`), and
  `x_k` passing the tests `j < n(k)`, one has `n(k) > j` for large `k`. No metric on the maps is
  needed: the countable family of tests replaces the defect.
* `limitRowSpacetimeWholeSequence_of_tests`: `LimitRowSpacetimeWholeSequenceStatement E` over
  the one child `LimitRowAlongWholeTestsStatement E` (countable determination).

*Comparison with the other subsequence principles.* `LimitRowWindowSmoothSubseqStatement` is a
statement about membership of one point in `ℛ*`, a property of a fixed sequence of numbers
(the curvature radii along a fixed approximating sequence), like `isSmoothAt_iff_forall_subseq`;
the glued maps are instead existential witnesses, different along different subsequences, so
those principles do not apply to them. The bypass `LimitRowLocalChartsAlongStatement` is itself
along a further subsequence of every subsequence. What the whole sequence needs is a
countable family of tests determining `LimitRowSpacetimeMapsAlong'`; that is the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE uX
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The generic diagonal principle -/

open scoped Classical in
/-- **Subsequences of subsequences give the whole sequence, for countably many tests.** If
`X k` are nonempty, `Q j k : X k → Prop` (`j : ℕ`) are tests, and along a further subsequence
`σ ∘ ns` of every subsequence `σ` some choice passes every test eventually, then some choice
along the whole sequence passes every test eventually. -/
theorem exists_eventually_tests_of_forall_subseq {X : ℕ → Type uX} [∀ k, Nonempty (X k)]
    (Q : ℕ → ∀ k, X k → Prop)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ x : ∀ k, X (σ (ns k)), ∀ j, ∀ᶠ k in atTop, Q j (σ (ns k)) (x k)) :
    ∃ x : ∀ k, X k, ∀ j, ∀ᶠ k in atTop, Q j k (x k) := by
  set P : ℕ → ℕ → Prop := fun k n => ∃ x : X k, ∀ j < n, Q j k x
  have hev : ∀ n, ∀ᶠ k in atTop, P k n := by
    intro n
    by_contra hne
    rw [not_eventually] at hne
    obtain ⟨σ, hσ, hσP⟩ := extraction_of_frequently_atTop hne
    obtain ⟨ns, hns, x, hx⟩ := h σ hσ
    have hall : ∀ᶠ k in atTop, ∀ j ∈ Iio n, Q j (σ (ns k)) (x k) :=
      (eventually_all_finite (finite_Iio n)).2 fun j _ => hx j
    obtain ⟨k, hk⟩ := hall.exists
    exact hσP (ns k) ⟨x k, fun j hj => hk j hj⟩
  have hP0 : ∀ k, P k 0 := fun k => ⟨Classical.arbitrary _, fun j hj => absurd hj (by omega)⟩
  have hspec : ∀ k, P k (Nat.findGreatest (P k) k) := fun k =>
    Nat.findGreatest_spec (Nat.zero_le k) (hP0 k)
  refine ⟨fun k => Classical.choose (hspec k), fun j => ?_⟩
  filter_upwards [hev (j + 1), eventually_ge_atTop (j + 1)] with k hk hjk
  have hle : j + 1 ≤ Nat.findGreatest (P k) k := Nat.le_findGreatest hjk hk
  exact Classical.choose_spec (hspec k) j (by omega)

/-! ## The whole sequence over countable determination -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (countable determination of the glued maps).** In the situation of the core, there
are countably many tests `Q j k` on pairs `(U, ψ)` of a set of `R` and a map into the row
`Z (φ k)` such that (i) the domains and maps of glued maps along every subsequence `κ` pass
every test eventually (at the indices `κ k`), and (ii) any sequence of pairs passing every test
eventually yields glued maps along the whole sequence.

*Why true.* `ℛ*` is open (`isOpen_limitRowStar`) in the locally compact, second countable
regular part, so it has a compact exhaustion `K_m` and is covered by countably many chart
boxes of regular charts `(c_i, c'_i)` (each regular chart of `ℛ*` is related to these by fixed
smooth time-preserving transitions, so `C^p` convergence on compacta transfers from the `c_i`
to every chart by the chain rule with `k`-independent Jacobians). The tests, one per
`(m, i, p, n)`: `(U, ψ)` has `U` open in `ℛ*` with `ψ` injective on its time slices and smooth
there (slices and space-time reads); `K_m ⊆ U`; the `C^p` distances on `K_m`-boxes of
`(c_i, c'_i)` of the metric, time-vector and density coefficients (density against
`limitRowStarDensity`) and the two-point kernel defect on the compact
`K_m × K_m ∩ {t(y) ≤ t(x) - 1/(m+1)}` are `< 1/(n+1)` (no floor is a test: floors have
constants depending on the maps). (i) holds by the fields of the glued maps; the density limit
of any glued maps
agrees with `limitRowStarDensity` on `ℛ*`, both being continuous there, nonnegative and
densities of `ν^∞` in charts (`density_eq`, `limitRowStarDensity_density_eq`). (ii): the
domains are replaced by `int K_{m(k)}` for a nondecreasing `m(k) → ∞` with `K_{m(k)} ⊆ U_k`
(and `∅` before the per-`k` tests hold), the maps are kept, the density limit is
`limitRowStarDensity`, and the floors follow from the convergence as in the proof of
Theorem 9.31 (the reductions `limitRowGlueRadiusFloor_of_children` and
`limitRowGlueDensityFloor_of_children`, `LimitRowGlueFloorsChildren.lean`, for the maps of a
core). -/
def LimitRowAlongWholeTestsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∃ Q : ℕ → ∀ k : ℕ, Set R.flow.SpaceTime × (R.flow.SpaceTime → (Z (φ k)).M) → Prop,
        (∀ κ : ℕ → ℕ, StrictMono κ →
          ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
          ∀ j, ∀ᶠ k in atTop, Q j (κ k) (D.domain k, D.map k)) ∧
        ∀ x : ∀ k : ℕ, Set R.flow.SpaceTime × (R.flow.SpaceTime → (Z (φ k)).M),
          (∀ j, ∀ᶠ k in atTop, Q j k (x k)) →
          Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)

/-- **The whole-sequence principle over countable determination**
(`exists_eventually_tests_of_forall_subseq` with the tests of the child). -/
theorem limitRowSpacetimeWholeSequence_of_tests
    (htests : LimitRowAlongWholeTestsStatement.{u} E) :
    LimitRowSpacetimeWholeSequenceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat hsub
  obtain ⟨Q, hQ1, hQ2⟩ := htests Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hne : ∀ k, Nonempty (Set R.flow.SpaceTime × (R.flow.SpaceTime → (Z (φ k)).M)) :=
    fun k => ⟨(∅, fun _ => (Z (φ k)).p)⟩
  obtain ⟨x, hx⟩ := exists_eventually_tests_of_forall_subseq
    (X := fun k => Set R.flow.SpaceTime × (R.flow.SpaceTime → (Z (φ k)).M)) Q
    (fun σ hσ => by
      obtain ⟨ns, hns, ⟨D⟩⟩ := hsub σ hσ
      exact ⟨ns, hns, fun k => (D.domain k, D.map k), hQ1 (σ ∘ ns) (hσ.comp hns) D⟩)
  exact hQ2 x hx

end RicciFlow.Bamler.Structure
