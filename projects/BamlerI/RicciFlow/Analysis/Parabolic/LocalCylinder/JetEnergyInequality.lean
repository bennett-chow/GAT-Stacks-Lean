/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.FiniteFamilyEnergy
import RicciFlow.Analysis.Calculus.CoordinateJetEnergy

/-! # Actual jet-energy inequality from an explicit commutator-source bound -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The actual k-th spatial jet energy satisfies the required coercive
Bernstein inequality once its actual differentiated sources are bounded.
This is an intermediate interface: the source estimate is still a producer
obligation, not an additional hypothesis of the original higher-jet theorem. -/
theorem cylinderOperator_coordinateJetEnergy_le
    {a b t : ℝ} {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (u : ℝ → E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) {ell K : ℝ} (hell : 0 < ell)
    (helliptic : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤
      ∑ i, ∑ j, A t x i j * z i * z j)
    (hsource : (∑ v : Fin k → ι,
        cylinderOperator a b e A drift
          (fun s y => coordinateJetComponent e k (u s) v y) t x ^ 2) ≤
      K ^ 2 * ((∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) +
        coordinateJetEnergy e (k + 1) (u t) x)) :
    cylinderOperator a b e A drift (fun s y => coordinateJetEnergy e k (u s) y) t x ≤
      -ell * coordinateJetEnergy e (k + 1) (u t) x +
        (2 * (1 + (1 + K ^ 2) / ell + ell)) *
          ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x := by
  let f (v : Fin k → ι) (s : ℝ) (y : E) := coordinateJetComponent e k (u s) v y
  have hd := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn hU hu k
  have hc (v : Fin k → ι) : ContDiffOn ℝ ∞ (Function.uncurry (f v)) (Icc a b ×ˢ U) := by
    let L : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ (E [×k]→L[ℝ] ℝ)).flipMultilinear (fun i => e (v i))
    exact L.contDiff.comp_contDiffOn hd
  have hft (v : Fin k → ι) : DifferentiableWithinAt ℝ (fun s => f v s x) (Icc a b) t :=
    ((hc v).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hx⟩)).differentiableOn (by simp) t ht
  have hfs (v : Fin k → ι) : ContDiffAt ℝ 2 (f v t) x :=
    (((hc v).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hslice : ContDiffAt ℝ (k + 1) (u t) x :=
    ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hnext := coordinateJetEnergy_succ e k hslice
  have hlow : 0 ≤ ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
  rw [hnext] at hsource ⊢
  have h := cylinderOperator_finite_energy_le_of_source_bound a b e A drift f t x hft hfs
    hell hlow helliptic hsource
  have hC : 0 ≤ 1 + (1 + K ^ 2) / ell + ell := by positivity
  have hlast : coordinateJetEnergy e k (u t) x ≤
      ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)))
  have hc := mul_le_mul_of_nonneg_left hlast hC
  change cylinderOperator a b e A drift
    (fun s y => coordinateJetEnergy e k (u s) y) t x ≤ _ at h
  change _ ≤ -ell * (∑ v, ‖fderiv ℝ (coordinateJetComponent e k (u t) v) x‖ ^ 2) +
    2 * (1 + (1 + K ^ 2) / ell + ell) *
      ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x
  change _ ≤ -ell * (∑ v, ‖fderiv ℝ (coordinateJetComponent e k (u t) v) x‖ ^ 2) +
    (1 + (1 + K ^ 2) / ell + ell) *
      (coordinateJetEnergy e k (u t) x +
        ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) at h
  nlinarith only [h, hc]

end RicciFlow.Analysis.Parabolic.LocalCylinder
