/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeProductBound

/-! # Pythagorean lower bound for Riemannian product distances

Apply a unit nonnegative linear functional to the two component speeds
of any smooth competing path. Optimizing the weights gives the sharp
Euclidean combination of the component length distances.
-/
open Set MeasureTheory Manifold Real
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

private theorem weighted_sqrt_bound {a b x y : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a * √x + b * √y ≤ √(x + y) := by
  have hsq : (a * √x + b * √y) ^ 2 ≤ (a ^ 2 + b ^ 2)*(√x ^ 2 + √y ^ 2) := by
    nlinarith [sq_nonneg (a * √y - b * √x)]
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at hsq
  have hupper := hsq.trans (mul_le_mul_of_nonneg_right hab (add_nonneg hx hy))
  nlinarith [Real.sq_sqrt (add_nonneg hx hy), Real.sqrt_nonneg (x + y)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Dual lower bound for a smooth product metric. -/
theorem weighted_factor_lengths_le_product
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (a b : ℝ≥0) (hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 1) (x y : M × N) :
    (a : ℝ≥0∞) * riemannianEDistOf g x.1 y.1 + (b : ℝ≥0∞) * riemannianEDistOf h x.2 y.2 ≤
      riemannianEDistOf (g.prod h) x y := by
  rw [edistOf_iInf (g.prod h)]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let γ₁ : Path x.1 y.1 := γ.map continuous_fst
  let γ₂ : Path x.2 y.2 := γ.map continuous_snd
  have h₁ : CMDiff 1 γ₁ := by
    simpa only [γ₁, Path.map_coe, Function.comp_def] using contMDiff_fst.comp hγ
  have h₂ : CMDiff 1 γ₂ := by
    simpa only [γ₂, Path.map_coe, Function.comp_def] using contMDiff_snd.comp hγ
  let U := fun t : unitInterval => g.inner (γ₁ t) (mfderiv% γ₁ t 1) (mfderiv% γ₁ t 1)
  let V := fun t : unitInterval => h.inner (γ₂ t) (mfderiv% γ₂ t 1) (mfderiv% γ₂ t 1)
  have hx : riemannianEDistOf g x.1 y.1 ≤ ∫⁻ t, ENNReal.ofReal √(U t) := by
    rw [edistOf_iInf]
    exact iInf_le_of_le γ₁ (iInf_le_of_le h₁ le_rfl)
  have hy : riemannianEDistOf h x.2 y.2 ≤ ∫⁻ t, ENNReal.ofReal √(V t) := by
    rw [edistOf_iInf]
    exact iInf_le_of_le γ₂ (iInf_le_of_le h₂ le_rfl)
  apply (add_le_add (mul_le_mul_of_nonneg_left hx (zero_le : 0 ≤ (a : ℝ≥0∞)))
    (mul_le_mul_of_nonneg_left hy (zero_le : 0 ≤ (b : ℝ≥0∞)))).trans
  apply (add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)).trans
  apply (le_lintegral_add _ _).trans
  apply lintegral_mono
  intro t
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg b.coe_nonneg (Real.sqrt_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hder₁ := mfderiv_comp_apply t
    (contMDiff_fst.contMDiffAt.mdifferentiableAt one_ne_zero)
    (hγ.contMDiffAt.mdifferentiableAt one_ne_zero) (1 : TangentSpace (𝓡∂ 1) t)
  have hder₂ := mfderiv_comp_apply t
    (contMDiff_snd.contMDiffAt.mdifferentiableAt one_ne_zero)
    (hγ.contMDiffAt.mdifferentiableAt one_ne_zero) (1 : TangentSpace (𝓡∂ 1) t)
  have hspeed : (g.prod h).inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1) = U t + V t := by
    rw [SmoothRiemannianMetric.prod_inner_mfderiv]
    dsimp only [U, V]
    change _ = g.inner (γ t).1 (mfderiv% (Prod.fst ∘ γ) t 1) (mfderiv% (Prod.fst ∘ γ) t 1) +
      h.inner (γ t).2 (mfderiv% (Prod.snd ∘ γ) t 1) (mfderiv% (Prod.snd ∘ γ) t 1)
    rw [hder₁, hder₂]
  rw [hspeed]
  exact weighted_sqrt_bound hab (gInner_self_nonneg g _ _) (gInner_self_nonneg h _ _)

/-- The intrinsic distance in a Riemannian product bounds the Euclidean
combination of the two factor distances from below. -/
theorem factor_lengths_sq_le_product [ConnectedSpace M] [ConnectedSpace N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (x y : M × N) :
    (riemannianEDistOf g x.1 y.1).toReal ^ 2 + (riemannianEDistOf h x.2 y.2).toReal ^ 2 ≤
      (riemannianEDistOf (g.prod h) x y).toReal ^ 2 := by
  let d₁ := (riemannianEDistOf g x.1 y.1).toReal
  let d₂ := (riemannianEDistOf h x.2 y.2).toReal
  let r := √(d₁ ^ 2 + d₂ ^ 2)
  have hsq : r ^ 2 = d₁ ^ 2 + d₂ ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · change d₁ ^ 2 + d₂ ^ 2 ≤ _
    rw [← hsq, hr]
    simp
  have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  let a : ℝ≥0 := ⟨d₁/r, div_nonneg ENNReal.toReal_nonneg hrpos.le⟩
  let b : ℝ≥0 := ⟨d₂/r, div_nonneg ENNReal.toReal_nonneg hrpos.le⟩
  have hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 1 := by
    change (d₁/r) ^ 2 + (d₂/r) ^ 2 ≤ 1
    field_simp
    linarith
  have hG := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ x y)
    (weighted_factor_lengths_le_product g h a b hab x y)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (riemannianEDistOf_ne_top _ _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (riemannianEDistOf_ne_top _ _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hG
  change d₁/r*d₁+d₂/r*d₂ ≤ _ at hG
  field_simp at hG
  change d₁ ^ 2 + d₂ ^ 2 ≤ _
  nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf (g.prod h) x y)]

end
end BryantBlueprint.SphericalEnd
