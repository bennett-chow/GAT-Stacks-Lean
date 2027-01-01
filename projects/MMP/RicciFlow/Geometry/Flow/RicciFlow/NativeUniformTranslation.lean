/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInputs

/-! # Uniform Lipschitz bounds for moving averages -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single Lipschitz bound for the averaging operators follows
from a bound for each integrable test separately. -/
def nativeUniformTranslationContract : Prop :=
  ∀ {E X : Type*} [MeasurableSpace E] [MetricSpace X]
    (μ : Measure E) (T : X → Measure E) (K : Set X) (C : ℝ),
    (∀ x ∈ K, T x ≤ ENNReal.ofReal C • μ) →
    (∀ g : E → ℝ, Measurable g → Integrable g μ →
      ∃ L : ℝ≥0, LipschitzOnWith L (fun x => ∫ w, g w ∂T x) K) →
    ∃ M : ℝ, 0 < M ∧
      ∀ g : E → ℝ, Integrable g μ → ∀ x ∈ K, ∀ y ∈ K,
        |(∫ w, g w ∂T x) - ∫ w, g w ∂T y| ≤ M * (∫ w, |g w| ∂μ) * dist x y

/-- Work on the one Banach space of the dominating measure.
The normalized difference functionals are pointwise bounded
by the individual Lipschitz constants. -/
theorem native_uniform_translation : nativeUniformTranslationContract := by
  intro E X _ _ μ T K C hdom hlip
  let F : K → (E →₁[μ] ℝ) →L[ℝ] ℝ := fun x =>
    L1.integralCLM.comp (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (hdom x x.2))
  have he (x : K) (g : E →₁[μ] ℝ) : F x g = ∫ w, g w ∂T x := by
    unfold F
    rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _)
  let Q : K × K → (E →₁[μ] ℝ) →L[ℝ] ℝ := fun p =>
    (dist p.1.val p.2.val)⁻¹ • (F p.1 - F p.2)
  have hq (x y : K) (g : E →₁[μ] ℝ) :
      ‖Q (x, y) g‖ = |(∫ w, g w ∂T x) - ∫ w, g w ∂T y| / dist x.val y.val := by
    simp only [Q, smul_apply, sub_apply, he,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg, div_eq_inv_mul]
  have hb (g : E →₁[μ] ℝ) : ∃ L : ℝ, ∀ p, ‖Q p g‖ ≤ L := by
    obtain ⟨L, hl⟩ := hlip g (Lp.stronglyMeasurable g).measurable (L1.integrable_coeFn g)
    refine ⟨L, ?_⟩
    rintro ⟨x, y⟩
    rw [hq]
    by_cases h : x.val = y.val
    · simp [h]
    · apply (div_le_iff₀ (dist_pos.mpr h)).mpr
      simpa only [Real.dist_eq] using hl.dist_le_mul x x.2 y y.2
  obtain ⟨L, hL⟩ := banach_steinhaus hb
  refine ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro g hg x hx y hy
  by_cases h : x = y
  · simp [h]
  let f := hg.toL1 g
  have hv (z) (hz : z ∈ K) : (∫ w, f w ∂T z) = ∫ w, g w ∂T z :=
    integral_congr_ae ((Measure.absolutelyContinuous_of_le_smul (hdom z hz)).ae_eq
      hg.coeFn_toL1)
  have hn : ‖f‖ = ∫ w, |g w| ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hg.coeFn_toL1.mono fun w hw => by
      change ‖hg.toL1 g w‖ = _
      rw [hw, Real.norm_eq_abs])
  let p : K × K := (⟨x, hx⟩, ⟨y, hy⟩)
  have ht : ‖Q p f‖ ≤ max L 1 * ‖f‖ := (Q p).le_of_opNorm_le
    ((hL p).trans (le_max_left _ _)) f
  rw [show ‖Q p f‖ = _ from hq ⟨x, hx⟩ ⟨y, hy⟩ f, hv x hx, hv y hy, hn] at ht
  exact (div_le_iff₀ (dist_pos.mpr h)).mp ht

end DifferentialGeometry.PDE.RicciFlow
end
