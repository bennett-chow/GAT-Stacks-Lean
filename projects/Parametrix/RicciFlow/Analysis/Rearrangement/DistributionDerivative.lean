/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.DistributionRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-! # Exact derivatives of the actual superlevel distribution radius -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
namespace RicciFlow.Analysis.Rearrangement

/-- Differentiating the actual volume radius gives the exact Euclidean surface
factor. The only derivative input is that of the actual superlevel volume. -/
theorem hasDerivAt_distributionRadius {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) {s F' : ℝ}
    (hF : HasDerivAt (fun t => μ.real {x | t < u x}) F' s)
    (hpos : 0 < μ.real {x | s < u x}) :
    HasDerivAt (distributionRadius n μ u)
      (F' / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1))) s := by
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := real_unitBall_volume_pos n
  have hR : DifferentiableAt ℝ (distributionRadius n μ u) s :=
    ((hF.div_const ω).rpow_const (Or.inl (ne_of_gt (div_pos hpos hω)))).differentiableAt
  have hp : HasDerivAt (fun t => ω * distributionRadius n μ u t ^ n)
      (ω * ((n : ℝ) * distributionRadius n μ u s ^ (n - 1) *
        deriv (distributionRadius n μ u) s)) s := (hR.hasDerivAt.pow n).const_mul ω
  have he : (fun t => μ.real {x | t < u x}) =
      (fun t => ω * distributionRadius n μ u t ^ n) := by
    funext t
    rw [distributionRadius_pow hn]
    exact (mul_div_cancel₀ _ hω.ne').symm
  have hcoef : ω * ((n : ℝ) * distributionRadius n μ u s ^ (n - 1) *
      deriv (distributionRadius n μ u) s) = F' := by
    rw [← he] at hp
    exact hp.unique hF
  have hrpos : 0 < distributionRadius n μ u s :=
    Real.rpow_pos_of_pos (div_pos hpos hω) _
  have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : distributionRadius n μ u s ^ (n - 1) ≠ 0 := pow_ne_zero _ hrpos.ne'
  convert hR.hasDerivAt using 1
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero hnn hω.ne') hpow)).mpr
  nlinarith [hcoef]

/-- A negative actual volume derivative gives a strictly negative actual radius
derivative, with the exact coefficient from the preceding theorem. -/
theorem deriv_distributionRadius_neg {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) {s F' : ℝ}
    (hF : HasDerivAt (fun t => μ.real {x | t < u x}) F' s)
    (hpos : 0 < μ.real {x | s < u x}) (hneg : F' < 0) :
    deriv (distributionRadius n μ u) s < 0 := by
  rw [(hasDerivAt_distributionRadius hn μ u hF hpos).deriv]
  have hrpos : 0 < distributionRadius n μ u s :=
    Real.rpow_pos_of_pos (div_pos hpos (real_unitBall_volume_pos n)) _
  exact div_neg_of_neg_of_pos hneg (mul_pos
    (mul_pos (Nat.cast_pos.mpr hn) (real_unitBall_volume_pos n)) (pow_pos hrpos _))

end RicciFlow.Analysis.Rearrangement
