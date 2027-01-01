/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrime

/-! # Countable determination of the point clause over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430) and Definition 6.10 (journal); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
l.4552–4561.

`limitRowWholePrimePointTests_of_children` proves `LimitRowWholePrimePointTestsStatement E`
(`LimitRowSpacetimeWholeSequencePrime.lean`) from two children:

* `LimitRowWholePrimeOnePointTestsStatement E` (**one point, countably many tests**): for a
  fixed limit point `p` and fixed slab times `sₖ → t(p)` in `(shiftStart, 0)`, convergence within
  `C` of row points `(yₖ, sₖ)` to `p` is determined by countably many per-index tests on `yₖ`;
* `LimitRowWholePrimeDenseStatement E` (**dense determination**): there is a countable
  `Q ⊆ ℛ*` such that glued maps along the whole sequence satisfying the point clause at the
  points of `Q`, along the fixed times `lrwspTime`, satisfy the whole point clause.

The tests of the point clause are those of the first child at the points of `Q`, applied to
the values of the maps there.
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
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The fixed slab times attached to a limit time `t`: `t` itself when it lies in
`(shiftStart, 0)` of the row `Z (φ k)`, and the midpoint `shiftStart / 2` otherwise. -/
def lrwspTime {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if t ∈ Ioo (Z (φ k)).shiftStart 0 then t else (Z (φ k)).shiftStart / 2

theorem lrwspTime_mem {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (t : ℝ) (k : ℕ) :
    lrwspTime Z φ t k ∈ Ioo (Z (φ k)).shiftStart 0 := by
  unfold lrwspTime
  split_ifs with h
  · exact h
  · have := (Z (φ k)).shiftStart_lt
    constructor <;> linarith

theorem tendsto_lrwspTime {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) {a t : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (hat : a < t) (ht : t < 0) :
    Tendsto (lrwspTime Z φ t) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop M] with k hk
  have h1 := hlt (k - M)
  rw [Nat.sub_add_cancel hk] at h1
  unfold lrwspTime
  split_ifs with h
  · rfl
  · exact absurd ⟨by linarith, ht⟩ h

variable (E) in
/-- **Child (one point, countably many tests).** For a limit point `p` and slab times
`sₖ ∈ (shiftStart, 0)` of the rows with `sₖ → t(p)`, there are countably many tests `T j k` on
points of `Z (φ k)` such that (i) row points `yₖ` of `Z (φ (κ k))` converging within `C` to `p`
along a subsequence `κ`, at the times `s (κ k)`, pass every test eventually (at the indices
`κ k`), and (ii) row points along the whole sequence passing every test eventually converge
within `C` to `p` at the times `sₖ`.

*Why true.* Convergence within `C` (`PointConvergesWithin`, journal Definition 6.10) is the
convergence of the times (given) and, for each compact `[a, b]` of the past `(-∞, t(p))`,
exceptional sets `E_k` of measure `→ 0` with eventual time-set conditions and eventually
uniform `W₁` bounds off `E_k` between the embedded backward kernels. The tests, one per
rational `a' < b' < t(p)` and `m`, ask at index `k` for an exceptional set in `[a', b']` of
measure `≤ 1/(m+1)` with the time-set conditions at `k` and the `W₁` bound `1/(m+1)` off it.
(i) is immediate from the definition.
(ii): every real `[a, b]` of the past lies in a rational `[a', b']` and the conditions restrict to
subintervals; for fixed `[a', b']` the diagonal `m(k) → ∞` (largest `m ≤ k` passed at `k`)
gives the exceptional sets. The row point exists in the slab pair at every time `sₖ < 0`
since the pole kernel has full support there (`slabConjugate_support_eq_univ`). -/
def LimitRowWholePrimeOnePointTestsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (p : R.flow.SpaceTime) (s : ℕ → ℝ),
    (∀ k, s k ∈ Ioo (Z (φ k)).shiftStart 0) → Tendsto s atTop (𝓝 (p.time : ℝ)) →
    ∃ T : ℕ → ∀ k : ℕ, (Z (φ k)).M → Prop,
      (∀ κ : ℕ → ℕ, StrictMono κ → ∀ y : ∀ k, (Z (φ (κ k))).M,
        LimitRowAlongPointsConverge C κ (fun k => s (κ k)) y p →
        ∀ j, ∀ᶠ k in atTop, T j (κ k) (y k)) ∧
      ∀ y : ∀ k, (Z (φ k)).M, (∀ j, ∀ᶠ k in atTop, T j k (y k)) →
        LimitRowAlongPointsConverge C id s y p

variable (E) in
/-- **Child (dense determination of the point clause).** In the situation of the core there is
a countable set `Q ⊆ ℛ*` such that glued maps `D` along the whole sequence whose row points
`(D.map k q, lrwspTime t(q) k)` converge within `C` to `q` for every `q ∈ Q` satisfy the point
clause at every `x ∈ ℛ*`, for all slab times `sₖ → t(x)`.

*Why true.* Take `Q` countable and dense in `ℛ*` (the regular part is second countable). Fix
`x ∈ ℛ*`, `sₖ → t(x)`, a compact `[a, b]` of `(-∞, t(x))` and `ε > 0`. Choose `q ∈ Q` in a small
parabolic chart neighbourhood of `x` inside `ℛ*`, with `t(q) > b`. On the limit side the backward
kernels of `q` and `x` are `W₁`-close at the times of `[a, b]` (`x` is regular: smooth flow and
smooth kernel near `x`). On the row side, at a time `t ≤ b`, the `W₁` distance between the
backward kernels of `(ψ_k x, sₖ)` and `(ψ_k q, t(q))` is bounded by the `g_k`-length of the image of
a short segment from `q` to `x` at a common time (backward kernels are `1`-Lipschitz in `W₁`) plus
the variation of the kernel of the point `ψ_k x` between the times `sₖ` and `t(q)` (bounded by
Shi-type interior estimates on `P(ψ_k x; r)`, `r` the radius floor), both small uniformly for
large `k` by the joint metric and time-vector fields and `radius_lower`. The embeddings of `C`
are isometric, and the exceptional sets of `q` serve for `x`. -/
def LimitRowWholePrimeDenseStatement : Prop :=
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
      ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ Q ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧
        ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id,
          (∀ q ∈ Q, LimitRowAlongPointsConverge C id (lrwspTime Z φ q.time)
            (fun k => D.map k q) q) →
          ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ s : ℕ → ℝ,
            Tendsto s atTop (𝓝 (x.time : ℝ)) → (∀ k, s k ∈ Ico (Z (φ k)).shiftStart 0) →
            LimitRowAlongPointsConverge C id s (fun k => D.map k x) x

/-- **Countable determination of the point clause over its two children**: the tests of the
one-point child at the points of the countable set of the dense child. -/
theorem limitRowWholePrimePointTests_of_children
    (hone : LimitRowWholePrimeOnePointTestsStatement.{u} E)
    (hdense : LimitRowWholePrimeDenseStatement.{u} E) :
    LimitRowWholePrimePointTestsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨Q, hQc, hQS, hQ⟩ := hdense Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · refine ⟨fun _ _ _ => True, fun _ _ _ _ => Eventually.of_forall fun _ => trivial,
      fun D _ => hQ D fun q hq => ?_⟩
    rw [hQe] at hq
    exact hq.elim
  obtain ⟨f, hf⟩ := hQc.exists_eq_range hQne
  have hfS : ∀ i, f i ∈ limitRowStar Z φ R C M a hI hIn hcompat := fun i =>
    hQS (hf ▸ mem_range_self i)
  have htime : ∀ i, (f i).time.1 ∈ Ioo a 0 := fun i => by
    obtain ⟨h, -⟩ := hfS i
    exact h
  have hT : ∀ i, ∃ T : ℕ → ∀ k : ℕ, (Z (φ k)).M → Prop,
      (∀ κ : ℕ → ℕ, StrictMono κ → ∀ y : ∀ k, (Z (φ (κ k))).M,
        LimitRowAlongPointsConverge C κ (fun k => lrwspTime Z φ (f i).time (κ k)) y (f i) →
        ∀ j, ∀ᶠ k in atTop, T j (κ k) (y k)) ∧
      ∀ y : ∀ k, (Z (φ k)).M, (∀ j, ∀ᶠ k in atTop, T j k (y k)) →
        LimitRowAlongPointsConverge C id (lrwspTime Z φ (f i).time) y (f i) := fun i =>
    hone Y Z φ R C (f i) _ (lrwspTime_mem Z φ _)
      (tendsto_lrwspTime Z φ hlt (htime i).1 (htime i).2)
  choose T hT1 hT2 using hT
  refine ⟨fun j k ψ => T j.unpair.1 j.unpair.2 k (ψ (f j.unpair.1)), ?_, ?_⟩
  · intro κ hκ D j
    refine hT1 j.unpair.1 κ hκ (fun k => D.map k (f j.unpair.1)) ?_ j.unpair.2
    refine D.point_tendsto _ (hfS _) _ ?_ fun k =>
      Ioo_subset_Ico_self (lrwspTime_mem Z φ _ (κ k))
    exact (tendsto_lrwspTime Z φ hlt (htime _).1 (htime _).2).comp hκ.tendsto_atTop
  · intro D hD
    refine hQ D fun q hq => ?_
    rw [hf] at hq
    obtain ⟨i, rfl⟩ := hq
    refine hT2 i (fun k => D.map k (f i)) fun j => ?_
    have h := hD (Nat.pair i j)
    simp only [Nat.unpair_pair] at h
    exact h

end RicciFlow.Bamler.Structure
