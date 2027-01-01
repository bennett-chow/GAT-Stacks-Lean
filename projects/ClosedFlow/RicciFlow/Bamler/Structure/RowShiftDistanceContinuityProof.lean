/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowShiftContinuityChildren
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz

/-! # Child (B2) of Lemma 19.1: uniform continuity of the row distances

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift`, l.7379 ("by the
continuity of a smooth Ricci flow"). We prove `RowShiftDistanceContinuityStatement`.

Enlarge the window `[a, b]` to `[a₀, b] ⊆ (-T_i, 0)` with `a₀ < a`. On the compact
`[a₀, b] × M_i` the curvature of the row is bounded by `C`, so DifferentialGeometry's
`PDE.RicciFlow.metric_inner_exp_bounds_of_curvature_bound` gives `g_s ≤ e^{K|s - u|} g_u` on the
window, hence `d_s ≤ e^{K|s - u|} d_u` (`edistOf_le_of_quad`). The diameters on `[a, b]` are
bounded by comparison with the compact slice at `b` (`exists_riemannianEDistOf_le_of_compact`),
and `(e^{K|t|} - 1) e^{K|t|} · diam → 0` as `t → 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal Manifold

namespace RicciFlow.Bamler.Structure

namespace RowShiftDistanceContinuity

/-- Two extended distances, each at most `c ≥ 1` times the other, the second at most `D`,
differ by at most `(c - 1) c D` after `toReal`. -/
theorem abs_toReal_sub_le {e₁ e₂ : ℝ≥0∞} {c D : ℝ} (hc : 1 ≤ c) (hD : 0 ≤ D)
    (h₁ : e₁ ≤ ENNReal.ofReal c * e₂) (h₂ : e₂ ≤ ENNReal.ofReal c * e₁)
    (hD₂ : e₂ ≤ ENNReal.ofReal D) :
    |e₁.toReal - e₂.toReal| ≤ (c - 1) * c * D := by
  have hc0 : 0 ≤ c := by linarith
  have he₂ : e₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD₂
  have he₁ : e₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he₂) h₁
  have r₁ : e₁.toReal ≤ c * e₂.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he₂) h₁
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at this
  have r₂ : e₂.toReal ≤ c * e₁.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he₁) h₂
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at this
  have r₃ : e₂.toReal ≤ D := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD₂
    rwa [ENNReal.toReal_ofReal hD] at this
  have p₁ : 0 ≤ e₁.toReal := ENNReal.toReal_nonneg
  have p₂ : 0 ≤ e₂.toReal := ENNReal.toReal_nonneg
  have hc1 : 0 ≤ c - 1 := by linarith
  have r₄ : e₁.toReal ≤ c * D := r₁.trans (mul_le_mul_of_nonneg_left r₃ hc0)
  have s₁ : (c - 1) * e₂.toReal ≤ (c - 1) * D := mul_le_mul_of_nonneg_left r₃ hc1
  have s₂ : (c - 1) * D ≤ (c - 1) * c * D := by
    have : 0 ≤ (c - 1) * (c - 1) * D := mul_nonneg (mul_nonneg hc1 hc1) hD
    nlinarith
  have s₃ : (c - 1) * e₁.toReal ≤ (c - 1) * (c * D) := mul_le_mul_of_nonneg_left r₄ hc1
  rw [abs_le]
  constructor <;> nlinarith

end RowShiftDistanceContinuity

open RowShiftContinuity RowShiftDistanceContinuity

/-- **Child (B2) of Lemma 19.1** (Bamler III, l.7379): uniform continuity of the row distances
under small backward shifts on a compact window `[a, b] ⊆ (-T_i, 0)`. -/
theorem rowShiftDistanceContinuity : RowShiftDistanceContinuityStatement := by
  intro n _ S i a b ε hab hε
  by_cases hab' : a ≤ b
  swap
  · exact ⟨1, one_pos, fun t _ _ σ σ' hσ => absurd (hσ.1.trans hσ.2) hab'⟩
  -- room below the window
  have hopen : IsOpen (limitTimes (S.T i)) :=
    (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen a (hab ⟨le_rfl, hab'⟩)
  set a₀ := a - ρ / 2 with ha₀def
  have ha₀ : a₀ ∈ limitTimes (S.T i) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hW : Icc a₀ b ⊆ limitTimes (S.T i) :=
    (limitTimes_ordConnected (S.T i)).out ha₀ (hab ⟨hab', le_rfl⟩)
  have ha₀b : a₀ < b := by linarith
  -- the row as a solution on the window
  let D := RealTimeInterval.closed a₀ b ha₀b.le
  let Sol : SolutionOn (I := 𝓡 n) (M := S.M i) D := { base := { metric := S.g i } }
  have hSol : IsSolutionOn Sol :=
    ((S.isRicciFlowOn i).mono hW).isSolutionOn (D := D) (uniqueDiffOn_Icc ha₀b)
  -- the curvature bound on the compact slab
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc.prod (isCompact_univ (X := S.M i))) hSol.continuousOn_riemannNorm
  have hRm : ∀ r ∈ Icc a₀ b, ∀ x,
      normSq0S (Sol.base.metric r) x 4 (Sol.base.rm04 r x) ≤ C ^ 2 := by
    intro r hr x
    have h := hC (r, x) ⟨hr, mem_univ x⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    by_cases h0 : 0 ≤ normSq0S (Sol.base.metric r) x 4 (Sol.base.rm04 r x)
    · rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    · exact (lt_of_not_ge h0).le.trans (sq_nonneg _)
  set K := 2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2 * Real.sqrt (C ^ 2)
    with hKdef
  have hK : 0 ≤ K := by positivity
  -- the distance comparison on the window
  have hq : ∀ s ∈ Icc a₀ b, ∀ u ∈ Icc a₀ b, ∀ x y : S.M i,
      riemannianEDistOf (S.g i s) x y ≤
        ENNReal.ofReal (Real.exp (K * |s - u|)) * riemannianEDistOf (S.g i u) x y := by
    intro s hs u hu x y
    have h := edistOf_le_of_quad (S.g i u) (S.g i s) (c := Real.exp (K * |s - u|))
      (Real.exp_pos _) (fun z v =>
        (metric_inner_exp_bounds_of_curvature_bound Sol hSol subset_rfl subset_rfl z
          (fun r hr => hRm r hr z) hs hu v).2) x y
    refine h.trans ?_
    gcongr
    have h1 : 1 ≤ Real.exp (K * |s - u|) := Real.one_le_exp (by positivity)
    exact Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, by nlinarith⟩
  -- the diameter bound on `[a, b]`
  obtain ⟨Dm, hDm⟩ := exists_riemannianEDistOf_le_of_compact (S.g i b)
  set Dσ := Real.exp (K * (b - a₀)) * max Dm 0 with hDσdef
  have hDσ : 0 ≤ Dσ := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hdiam : ∀ σ ∈ Icc a₀ b, ∀ x y : S.M i,
      riemannianEDistOf (S.g i σ) x y ≤ ENNReal.ofReal Dσ := by
    intro σ hσ x y
    refine (hq σ hσ b (right_mem_Icc.2 ha₀b.le) x y).trans ?_
    rw [hDσdef, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      ((hDm x y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hσ.2])]
    linarith [hσ.1]
  -- the choice of `η`
  have hf : Continuous fun s : ℝ =>
      (Real.exp (K * |s|) - 1) * Real.exp (K * |s|) * Dσ := by fun_prop
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.mp hf 0 ε hε
  refine ⟨min δ (ρ / 2), lt_min hδ (by positivity), ?_⟩
  intro t ht ht0 σ σ' hσ hσ' x y
  have htδ : -δ < t := (neg_le_neg (min_le_left _ _)).trans_lt ht
  have htρ : -(ρ / 2) < t := (neg_le_neg (min_le_right _ _)).trans_lt ht
  have hσW : (σ : ℝ) ∈ Icc a₀ b := ⟨by linarith [hσ.1], hσ.2⟩
  have hσ'W : (σ' : ℝ) ∈ Icc a₀ b :=
    ⟨by rw [hσ']; linarith [hσ.1], by rw [hσ']; linarith [hσ.2]⟩
  have hdist : ∀ (τ : limitTimes (S.T i)) (x y : (S.rowFlow i).Slice τ),
      dist x y = (riemannianEDistOf (S.g i τ) x y).toReal := fun τ x y => by
    rw [dist_edist]
    rfl
  have habs : |(σ : ℝ) - σ'| = |t| := by
    rw [hσ', show (σ : ℝ) - (σ + t) = -t by ring, abs_neg]
  have habs' : |(σ' : ℝ) - σ| = |t| := by rw [abs_sub_comm, habs]
  have key := abs_toReal_sub_le (Real.one_le_exp (by positivity)) hDσ
    (hq σ hσW σ' hσ'W x y) ((hq σ' hσ'W σ hσW x y).trans_eq (by rw [habs', ← habs]))
    (hdiam σ' hσ'W x y)
  rw [hdist σ, hdist σ']
  change |(riemannianEDistOf (S.g i σ) x y).toReal - (riemannianEDistOf (S.g i σ') x y).toReal|
    ≤ ε
  refine key.trans ?_
  have h := hδf t (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨htδ, by linarith⟩)
  rw [Real.dist_eq] at h
  simp only [abs_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, sub_zero] at h
  rw [habs]
  exact (le_abs_self _).trans h.le

end RicciFlow.Bamler.Structure
