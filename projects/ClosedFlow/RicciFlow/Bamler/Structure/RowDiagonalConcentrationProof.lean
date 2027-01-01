/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowShiftKernelContinuityChildren
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity

/-! # Child (D) of (B3): diagonal concentration of the row kernels on a compact window

Bamler II (Inventiones 2023), Lemma 9.19(a) (`Lem_HK_regular_weak`), on a smooth row; Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift`, l.7379. We prove
`RowDiagonalConcentrationStatement` (`RowShiftKernelContinuityChildren.lean`).

* `RowDiagonalConcentration.exists_curvDerivNorm_le`: on a compact window `[a, b]` of the row,
  `|Rm| ≤ r⁻²` for some `r > 0` (continuity of `|Rm|` on the compact `[a - ρ/2, b] × M_i`).
* `RowDiagonalConcentration.exists_short_bound`: Lemma 9.19(a)
  (`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`, `A = 1`) on the identity
  regular chart of the row (`regularChartOfRicciFlowOn`), which is `H_n`-concentrated and
  intrinsic: if `τ - s ≤ r²` and `|Rm| ≤ r⁻²` on `[s, τ]`, then
  `d_{W₁}(ν_{x,τ;s}, δ_x) ≤ C₀ √(τ - s)`.
* `RowDiagonalConcentration.chain`: steps of length `r²`, through the kernel contraction
  `wassersteinOnePrimal_kernel_mono_of_terminal_times` and the triangle inequality, give
  `d_{W₁}(ν_{x,τ;s}, δ_x) ≤ (N + 1) C₀ r` when `τ - s ≤ (N + 1) r²`.
* `rowDiagonalConcentration`: with `N = ⌊(τ - s)/r²⌋`, `C = C₀ + 2 C₀ √(b - a) / r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal ENNReal Manifold

namespace RicciFlow.Bamler.Structure

open RowShiftContinuity

namespace RowDiagonalConcentration

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- `(-T, 0)` is open. -/
theorem isOpen_limitTimes (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- Every time of `(-T, 0)` has an earlier one. -/
theorem exists_lt_of_mem_limitTimes (T : ℝ≥0∞) :
    ∀ t ∈ limitTimes T, ∃ s ∈ limitTimes T, s < t := by
  intro t ht
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_limitTimes T) t ht
  refine ⟨t - ρ / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The equal-time kernel is the point mass. -/
theorem kernelProbability_self {I : Set ℝ} (F : MetricFlow.{0} I) (r : I) (h : r ≤ r)
    (x : F.Slice r) :
    F.kernelProbability r r h x = (Measure.dirac x).toProbabilityMeasure := by
  apply Subtype.ext
  change F.kernel r r h x = Measure.dirac x
  rw [F.kernel_refl r, ProbabilityTheory.Kernel.id_apply]

/-- **A curvature scale on a compact window of a row.** For `[a, b] ⊆ (-T_i, 0)` with `a ≤ b`
there is `r > 0` with `|Rm_{g_q}| ≤ r⁻²` on `M_i` for every `q ∈ [a, b]`. -/
theorem exists_curvDerivNorm_le {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) {a b : ℝ}
    (hab : Icc a b ⊆ limitTimes (S.T i)) (hab' : a ≤ b) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc a b, ∀ y : S.M i,
      CheegerGromovCompactness.curvDerivNorm 0 (S.g i q) y ≤ (r ^ 2)⁻¹ := by
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_limitTimes (S.T i)) a (hab ⟨le_rfl, hab'⟩)
  set a₀ := a - ρ / 2 with ha₀def
  have ha₀ : a₀ ∈ limitTimes (S.T i) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hW : Icc a₀ b ⊆ limitTimes (S.T i) :=
    (limitTimes_ordConnected (S.T i)).out ha₀ (hab ⟨hab', le_rfl⟩)
  have ha₀b : a₀ < b := by linarith
  let D := RealTimeInterval.closed a₀ b ha₀b.le
  let Sol : SolutionOn (I := 𝓡 n) (M := S.M i) D := { base := { metric := S.g i } }
  have hSol : IsSolutionOn Sol :=
    ((S.isRicciFlowOn i).mono hW).isSolutionOn (D := D) (uniqueDiffOn_Icc ha₀b)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc.prod (isCompact_univ (X := S.M i))) hSol.continuousOn_riemannNorm
  set L := max C 0 + 1 with hL
  have hL1 : 1 ≤ L := by linarith [le_max_right C 0]
  refine ⟨L⁻¹, inv_pos.2 (by linarith), fun q hq y => ?_⟩
  have h := hC (q, y) ⟨⟨by linarith [hq.1], hq.2⟩, mem_univ y⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [inv_pow, inv_inv]
  change Real.sqrt (normSq0S (Sol.base.metric q) y 4 (Sol.base.rm04 q y)) ≤ L ^ 2
  refine h.trans ?_
  nlinarith [le_max_left C 0]

/-- **Lemma 9.19(a) on a row** (Bamler II, `Lem_HK_regular_weak` (a), `A = 1`). There is `C₀ > 0`
such that on every row, if `s ≤ τ`, `τ - s ≤ r²` and `|Rm| ≤ r⁻²` on `M_i × [s, τ]`, then
`d_{W₁}^{g_s}(ν_{x,τ;s}, δ_x) ≤ C₀ √(τ - s)`. -/
theorem exists_short_bound {n : ℕ} [NeZero n] :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (S : SmoothSeq n) (i : ℕ) {r : ℝ}, 0 < r →
      ∀ (s τ : limitTimes (S.T i)) (hsτ : s ≤ τ), (τ : ℝ) - s ≤ r ^ 2 →
      (∀ q ∈ Icc (s : ℝ) τ, ∀ y : S.M i,
        CheegerGromovCompactness.curvDerivNorm 0 (S.g i q) y ≤ (r ^ 2)⁻¹) →
      ∀ x : (S.rowFlow i).Slice τ,
        wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
            (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure ≤
          ENNReal.ofReal (C₀ * Real.sqrt ((τ : ℝ) - s)) := by
  obtain ⟨C₀, hC₀, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt.{0}
    n (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) 1
  refine ⟨C₀, hC₀, ?_⟩
  intro S i r hr s τ hsτ hgap hcurv x
  have hJc := limitTimes_ordConnected (S.T i)
  have hJl := exists_lt_of_mem_limitTimes (S.T i)
  let φ := regularChartOfRicciFlowOn hJc hJl (S.isRicciFlowOn i) (S.isKernel i)
  have hsτ' : (s : ℝ) ≤ τ := hsτ
  have : CompactSpace φ.Carrier := (inferInstance : CompactSpace (S.M i))
  have hcurv' : ∀ z ∈ StdParabolic.parabolicNbhd φ.metric (show φ.Carrier from x) τ r
      (-((τ : ℝ) - s)),
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹ := by
    rintro ⟨q, y⟩ ⟨hq, -⟩
    have hq1 : q ∈ uIcc (τ : ℝ) (τ + -((τ : ℝ) - s)) := hq
    rw [show (τ : ℝ) + -((τ : ℝ) - s) = s by ring, uIcc_of_ge hsτ'] at hq1
    exact hcurv q hq1 y
  have h := hW (S.rowFlow i) hJc hJl
    (isHConcentrated_metricFlowOfRicciFlowOn hJc (S.isRicciFlowOn i) (S.isKernel i))
    (isIntrinsic_metricFlowOfRicciFlowOn hJc (S.isRicciFlowOn i)
      (S.isKernel i)).isAlmostAlwaysIntrinsic φ rfl
    (show φ.Carrier from x) s τ s.2 τ.2 hsτ hr (by rw [one_mul]; exact hgap)
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) hcurv'
  rw [wassersteinOnePrimal_comm]
  exact h

/-- **Chaining short steps.** If every step of length at most `r²` inside `[a, b]` costs at most
`C₀ √(τ - s)`, then `d_{W₁}(ν_{x,τ;s}, δ_x) ≤ (N + 1) C₀ r` whenever `τ - s ≤ (N + 1) r²`. -/
theorem chain {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) {a b r C₀ : ℝ}
    (hab : Icc a b ⊆ limitTimes (S.T i)) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hbase : ∀ (s τ : limitTimes (S.T i)) (hsτ : s ≤ τ), (s : ℝ) ∈ Icc a b →
      (τ : ℝ) ∈ Icc a b → (τ : ℝ) - s ≤ r ^ 2 → ∀ x : (S.rowFlow i).Slice τ,
      wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
          (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure ≤
        ENNReal.ofReal (C₀ * Real.sqrt ((τ : ℝ) - s)))
    (N : ℕ) : ∀ (s τ : limitTimes (S.T i)) (hsτ : s ≤ τ), (s : ℝ) ∈ Icc a b →
      (τ : ℝ) ∈ Icc a b → (τ : ℝ) - s ≤ (N + 1) * r ^ 2 → ∀ x : (S.rowFlow i).Slice τ,
      wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
          (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure ≤
        ENNReal.ofReal ((N + 1) * (C₀ * r)) := by
  have hsq : ∀ u : ℝ, u ≤ r ^ 2 → C₀ * Real.sqrt u ≤ C₀ * r := fun u hu =>
    mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq hr.le)) hC₀
  have hCr : 0 ≤ C₀ * r := mul_nonneg hC₀ hr.le
  induction N with
  | zero =>
    intro s τ hsτ hs hτ hg x
    rw [Nat.cast_zero, zero_add, one_mul] at hg ⊢
    exact (hbase s τ hsτ hs hτ hg x).trans (ENNReal.ofReal_le_ofReal (hsq _ hg))
  | succ N ih =>
    intro s τ hsτ hs hτ hg x
    by_cases hg' : (τ : ℝ) - s ≤ r ^ 2
    · refine (hbase s τ hsτ hs hτ hg' x).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (hsq _ hg').trans ?_
      have : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      push_cast
      nlinarith
    push Not at hg'
    have hσW : (τ : ℝ) - r ^ 2 ∈ Icc a b :=
      ⟨by linarith [hs.1], by linarith [hτ.2, sq_nonneg r]⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : limitTimes (S.T i), (σ : ℝ) = τ - r ^ 2 := ⟨⟨_, hab hσW⟩, rfl⟩
    have hsσ : s ≤ σ := by
      change (s : ℝ) ≤ σ
      rw [hσ]
      linarith
    have hστ : σ ≤ τ := by
      change (σ : ℝ) ≤ τ
      rw [hσ]
      linarith [sq_nonneg r]
    rw [← hσ] at hσW
    have h1 := wassersteinOnePrimal_kernel_mono_of_terminal_times (S.rowFlow i) s σ τ σ hsσ hστ
      le_rfl x (sliceId S i τ σ x)
    rw [kernelProbability_self] at h1
    have h2 := hbase σ τ hστ hσW hτ (by rw [hσ]; linarith) x
    rw [hσ, show (τ : ℝ) - (τ - r ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hr.le] at h2
    have h3 := ih s σ hsσ hs hσW (by rw [hσ]; push_cast at hg; linarith)
      (sliceId S i τ σ x)
    calc wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
          (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure
        ≤ wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
            ((S.rowFlow i).kernelProbability s σ hsσ (sliceId S i τ σ x)) +
          wassersteinOnePrimal ((S.rowFlow i).kernelProbability s σ hsσ (sliceId S i τ σ x))
            (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure :=
          wassersteinOnePrimal_triangle _ _ _
      _ ≤ ENNReal.ofReal (C₀ * r) + ENNReal.ofReal ((N + 1) * (C₀ * r)) :=
          add_le_add (h1.trans h2) h3
      _ = ENNReal.ofReal (((N + 1 : ℕ) + 1) * (C₀ * r)) := by
          rw [← ENNReal.ofReal_add hCr (by positivity)]
          congr 1
          push_cast
          ring

end RowDiagonalConcentration

open RowDiagonalConcentration

/-- **Child (D) of (B3): diagonal concentration of the row kernels on a compact window**
(Bamler II, Lemma 9.19(a), on a smooth row; Bamler III, l.7379). Take the curvature scale `r` of
the window and the constant `C₀` of Lemma 9.19(a); gaps `τ - s ≤ r²` cost `C₀ √(τ - s)`, longer
gaps are chained in `⌊(τ - s)/r²⌋ + 1` steps, giving `C = C₀ + 2 C₀ √(b - a) / r`. -/
theorem rowDiagonalConcentration : RowDiagonalConcentrationStatement := by
  intro n _ S i a b hab
  by_cases hab' : a ≤ b
  swap
  · exact ⟨0, le_rfl, fun s τ _ hs _ _ => (hab' (hs.1.trans hs.2)).elim⟩
  obtain ⟨r, hr, hcurv⟩ := exists_curvDerivNorm_le S i hab hab'
  obtain ⟨C₀, hC₀, hshort⟩ := exists_short_bound (n := n)
  have hbase : ∀ (s τ : limitTimes (S.T i)) (hsτ : s ≤ τ), (s : ℝ) ∈ Icc a b →
      (τ : ℝ) ∈ Icc a b → (τ : ℝ) - s ≤ r ^ 2 → ∀ x : (S.rowFlow i).Slice τ,
      wassersteinOnePrimal ((S.rowFlow i).kernelProbability s τ hsτ x)
          (Measure.dirac (sliceId S i τ s x)).toProbabilityMeasure ≤
        ENNReal.ofReal (C₀ * Real.sqrt ((τ : ℝ) - s)) :=
    fun s τ hsτ hs hτ hgap x =>
      hshort S i hr s τ hsτ hgap (fun q hq y => hcurv q ⟨hs.1.trans hq.1, hq.2.trans hτ.2⟩ y) x
  set β := Real.sqrt (b - a) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  refine ⟨C₀ + 2 * C₀ * β / r, by positivity, ?_⟩
  intro s τ hsτ hs hτ x
  have hst : (s : ℝ) ≤ τ := hsτ
  set u := Real.sqrt ((τ : ℝ) - s) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hextra : 0 ≤ 2 * C₀ * β / r * u := by positivity
  by_cases hg : (τ : ℝ) - s ≤ r ^ 2
  · refine (hbase s τ hsτ hs hτ hg x).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_mul]
    linarith
  push Not at hg
  have hr2 : 0 < r ^ 2 := by positivity
  set X := ((τ : ℝ) - s) / r ^ 2 with hX
  have hX1 : 1 < X := (one_lt_div hr2).2 hg
  have hN1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hN2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hgap : (τ : ℝ) - s ≤ (⌊X⌋₊ + 1) * r ^ 2 := by
    have : (τ : ℝ) - s = X * r ^ 2 := by rw [hX]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hN2.le hr2.le
  refine (chain S i hab hr hC₀.le hbase ⌊X⌋₊ s τ hsτ hs hτ hgap x).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have huu : u * u = (τ : ℝ) - s := Real.mul_self_sqrt (by linarith)
  have huβ : u ≤ β := Real.sqrt_le_sqrt (by linarith [hs.1, hτ.2])
  have hCr : 0 ≤ C₀ * r := mul_nonneg hC₀.le hr.le
  have e1 : ((⌊X⌋₊ : ℝ) + 1) * (C₀ * r) ≤ 2 * X * (C₀ * r) :=
    mul_le_mul_of_nonneg_right (by linarith) hCr
  have e2 : 2 * X * (C₀ * r) = 2 * C₀ * u * u / r := by
    rw [hX, mul_assoc (2 * C₀) u u, huu]
    field_simp
  have e3 : 2 * C₀ * u * u / r ≤ 2 * C₀ * β * u / r := by
    have : 2 * C₀ * u * u ≤ 2 * C₀ * β * u := by
      have := mul_le_mul_of_nonneg_right huβ (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * C₀) hu0)
      nlinarith
    exact div_le_div_of_nonneg_right this hr.le
  have e4 : 2 * C₀ * β * u / r = 2 * C₀ * β / r * u := by ring
  rw [add_mul]
  nlinarith [mul_nonneg hC₀.le hu0]

end RicciFlow.Bamler.Structure
