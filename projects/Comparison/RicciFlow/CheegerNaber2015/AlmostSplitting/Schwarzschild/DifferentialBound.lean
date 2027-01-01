/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.WeightedGram
import RicciFlow.CheegerNaber2015.Splitting.OperatorBound

/-! # Sharp directional control of the entire original splitting differential -/

noncomputable section

open Manifold
open DifferentialGeometry.Geometry.Operator
open scoped Manifold RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild

private def liftedCovector {m : ℝ} (hm : 0 < m) (e ξ : Direction) (z : chartDomain) :
    TangentSpace 𝓘(ℝ, Model) z := ∑ a, ξ.val a • gradFun (metric m hm) (cartComponent m e a) z

private theorem liftedCovector_norm {m : ℝ} (hm : 0 < m) (e ξ : Direction) (z : chartDomain) :
    (metric m hm).inner z (liftedCovector hm e ξ z) (liftedCovector hm e ξ z) =
      weightedGram hm e ξ z := by
  unfold liftedCovector weightedGram originalGram
  simp only [map_sum,sum_apply,map_smul,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(metric m hm).symm z (gradFun _ (cartComponent m e j) z) (gradFun _ (cartComponent m e i) z)]
  ring

def tupleDifferential (m : ℝ) (e : Direction) (z : chartDomain)
    (v : TangentSpace 𝓘(ℝ, Model) z) : E3 :=
  WithLp.toLp 2 (fun a => mvfderiv 𝓘(ℝ, Model) (cartComponent m e a) z v)

private theorem pairing_tupleDifferential {m : ℝ} (hm : 0 < m) (e ξ : Direction)
    (z : chartDomain) (v : TangentSpace 𝓘(ℝ, Model) z) :
    (metric m hm).inner z (liftedCovector hm e ξ z) v = ⟪ξ.val,tupleDifferential m e z v⟫ := by
  unfold liftedCovector
  simp only [map_sum,sum_apply,map_smul,smul_apply,
    inner_gradFun,PiLp.inner_apply,Real.inner_apply]
  rfl

/-- The operator bound has no target-rank factor. It uses the original pointwise
Riemannian norm on each tangent input and the full Euclidean norm on the three outputs. -/
theorem norm_tupleDifferential_le {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    {z : chartDomain} (hz : z ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4))
    (v : TangentSpace 𝓘(ℝ, Model) z) :
    ‖tupleDifferential m e z v‖ ≤
      (1+2*m) * Real.sqrt ((metric m hm).inner z v v) := by
  let d := tupleDifferential m e z v
  by_cases hd : d = 0
  · change ‖d‖ ≤ _
    rw [hd,norm_zero]; positivity
  have hpos := norm_pos_iff.mpr hd
  let ξ : Direction := ⟨‖d‖⁻¹ • d,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'])⟩
  have hpair : ⟪ξ.val,d⟫ = ‖d‖ := by
    change ⟪‖d‖⁻¹ • d,d⟫ = ‖d‖
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hpos.ne']
  have h := (metric m hm).abs_metric_inner_le_sqrt_metric_quadratic z (liftedCovector hm e ξ z) v
  rw [pairing_tupleDifferential,liftedCovector_norm] at h
  change |⟪ξ.val,d⟫| ≤ _ at h
  rw [hpair,abs_norm] at h
  apply h.trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,small_ball_weightedGram_le hm hm₁ e ξ hz⟩

end DifferentialGeometry.Schwarzschild
