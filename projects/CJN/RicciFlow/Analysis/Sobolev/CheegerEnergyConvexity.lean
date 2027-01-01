/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyLipschitz
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.MulAction
/-! Convexity of the actual half-integrated local slope energy and its L2
relaxation. Extended nonnegative energies, zero coefficients and infinite
values are treated explicitly. The resulting convexity does not assert
quadraticity, which requires additional geometry. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
private theorem ennreal_sq_convex {a b : ℝ≥0} (hab : a + b = 1) (A B : ℝ≥0∞) :
    ((a : ℝ≥0∞) * A + (b : ℝ≥0∞) * B) ^ 2 ≤
      (a : ℝ≥0∞) * A ^ 2 + (b : ℝ≥0∞) * B ^ 2 := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    simp [hb]
  by_cases hb : b = 0
  · subst b
    have ha : a = 1 := by simpa using hab
    simp [ha]
  by_cases hA : A = ∞
  · simp [hA, ha]
  by_cases hB : B = ∞
  · simp [hB, hb]
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  have hreal : ((a : ℝ) * A + (b : ℝ) * B) ^ 2 ≤
      (a : ℝ) * (A : ℝ) ^ 2 + (b : ℝ) * (B : ℝ) ^ 2 := by
    have hsum : (a : ℝ) + b = 1 := by exact_mod_cast hab
    exact (convexOn_pow (𝕜 := ℝ) 2).2 A.coe_nonneg B.coe_nonneg a.coe_nonneg b.coe_nonneg hsum
  exact_mod_cast hreal

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem lipschitzPreEnergy_convex_combination {μ : Measure X} {a b : ℝ≥0}
    (hab : a + b = 1) (f g : X → ℝ) :
    lipschitzPreEnergy μ (fun x => (a : ℝ) * f x + (b : ℝ) * g x) ≤
      (a : ℝ≥0∞) * lipschitzPreEnergy μ f + (b : ℝ≥0∞) * lipschitzPreEnergy μ g := by
  have hscale (c : ℝ≥0) : LipschitzWith c (fun y : ℝ => (c : ℝ) * y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg, le_refl]
  have hs (x : X) : asymptoticLipschitz (fun y => (a : ℝ) * f y + (b : ℝ) * g y) x ≤
      (a : ℝ≥0∞) * asymptoticLipschitz f x + (b : ℝ≥0∞) * asymptoticLipschitz g x :=
    (asymptoticLipschitz_add_le _ _ x).trans
      (add_le_add (asymptoticLipschitz_comp_le (hscale a) f x)
        (asymptoticLipschitz_comp_le (hscale b) g x))
  unfold lipschitzPreEnergy
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ x,
        ((a : ℝ≥0∞) * asymptoticLipschitz f x ^ 2 +
          (b : ℝ≥0∞) * asymptoticLipschitz g x ^ 2) ∂μ := by
      gcongr 1
      exact lintegral_mono fun x => (pow_le_pow_left' (hs x) 2).trans
        (ennreal_sq_convex hab _ _)
    _ = _ := by
      have hmf : Measurable (fun x => (a : ℝ≥0∞) * asymptoticLipschitz f x ^ 2) :=
        measurable_const.mul ((measurable_asymptoticLipschitz f).pow_const 2)
      rw [lintegral_add_left hmf
        (fun x => (b : ℝ≥0∞) * asymptoticLipschitz g x ^ 2),
        lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      ring

theorem cheegerEnergy_convex_combination {μ : Measure X} {a b : ℝ≥0}
    (hab : a + b = 1) (u v : Lp ℝ 2 μ) :
    cheegerEnergy μ ((a : ℝ) • u + (b : ℝ) • v) ≤
      (a : ℝ≥0∞) * cheegerEnergy μ u + (b : ℝ≥0∞) * cheegerEnergy μ v := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    simp [hb]
  by_cases hb : b = 0
  · subst b
    have ha : a = 1 := by simpa using hab
    simp [ha]
  by_cases hu : cheegerEnergy μ u = ∞
  · simp [hu, ha]
  by_cases hv : cheegerEnergy μ v = ∞
  · simp [hv, hb]
  obtain ⟨f, K, hK, hf, hflim, hEflim⟩ := exists_cheegerEnergy_recovery u hu
  obtain ⟨g, L, hL, hg, hglim, hEglim⟩ := exists_cheegerEnergy_recovery v hv
  let w : ℕ → X →ᵇ ℝ := fun n => (a : ℝ) • f n + (b : ℝ) • g n
  have hw (n : ℕ) : MemLp (w n) 2 μ :=
    ((hf n).const_smul (a : ℝ)).add ((hg n).const_smul (b : ℝ))
  have hwlim : Tendsto (fun n => (hw n).toLp (w n)) atTop
      (𝓝 ((a : ℝ) • u + (b : ℝ) • v)) := by
    have h := (hflim.const_smul (a : ℝ)).add (hglim.const_smul (b : ℝ))
    convert h using 1
    funext n
    exact (MemLp.toLp_add _ _).trans (congrArg₂ (· + ·)
      (MemLp.toLp_const_smul (a : ℝ) (hf n)) (MemLp.toLp_const_smul (b : ℝ) (hg n)))
  have hLip (n : ℕ) : LipschitzWith (‖(a : ℝ)‖₊ * K n + ‖(b : ℝ)‖₊ * L n) (w n) :=
    ((lipschitzWith_smul (a : ℝ)).comp (hK n)).add
      ((lipschitzWith_smul (b : ℝ)).comp (hL n))
  have hbnd (n : ℕ) : cheegerEnergy μ ((hw n).toLp (w n)) ≤
      (a : ℝ≥0∞) * lipschitzPreEnergy μ (f n) +
        (b : ℝ≥0∞) * lipschitzPreEnergy μ (g n) :=
    (cheegerEnergy_le_lipschitzPreEnergy (w n) (hLip n) (hw n)).trans
      (lipschitzPreEnergy_convex_combination hab (f n) (g n))
  have hElim := (((ENNReal.continuous_const_mul (a := (a : ℝ≥0∞)) ENNReal.coe_ne_top).tendsto
      (cheegerEnergy μ u)).comp hEflim).add
    (((ENNReal.continuous_const_mul (a := (b : ℝ≥0∞)) ENNReal.coe_ne_top).tendsto
      (cheegerEnergy μ v)).comp hEglim)
  exact (cheegerEnergy_le_liminf hwlim).trans
    ((liminf_le_liminf (Eventually.of_forall hbnd)).trans hElim.liminf_eq.le)

theorem convexOn_cheegerEnergy (μ : Measure X) :
    ConvexOn ℝ≥0 univ (cheegerEnergy μ) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b _ _ hab
  exact cheegerEnergy_convex_combination hab u v
end MeasureTheory
