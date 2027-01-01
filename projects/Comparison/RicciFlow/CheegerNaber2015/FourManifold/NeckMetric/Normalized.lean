/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Gauge
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Cartesian jets of one corrected chart in its own normalized dyadic unit. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "EndV" => V →L[ℝ] V
local notation "Id" => ContinuousLinearMap.id ℝ V

/-- Exact orthogonal factors alone accumulate along the chain. -/
def dyadicRotation {N : ℕ} (A : Fin N → V ≃ₗᵢ[ℝ] V) (i : Fin (N + 1)) : V ≃ₗᵢ[ℝ] V :=
  Fin.induction (LinearIsometryEquiv.refl ℝ V) (fun j B => B.trans (A j)) i

/-- Corrected Cartesian change of parameters in the current unit, after scaling out its
physical radius. Both halves of the normalization are explicit. -/
def normalizedDyadicLift {N : ℕ} (A : Fin N → V ≃ₗᵢ[ℝ] V) (G : Fin N → V → V)
    (i : Fin (N + 1)) : V → V :=
  Fin.cases id (fun j x => (2:ℝ) • A j (G j ((1/2:ℝ) • dyadicRotation A j.castSucc x))) i

/-- The normalized lift is within the displacement of one correction of the exact
orthogonal radial mark, with factor two from the change of units. -/
theorem normalizedDyadicLift_radius {N : ℕ} (A : Fin N → V ≃ₗᵢ[ℝ] V) (G : Fin N → V → V)
    {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ j x, ‖G j x - x‖ ≤ δ) (i : Fin (N + 1)) (x : V) :
    |‖normalizedDyadicLift A G i x‖ - ‖x‖| ≤ 2 * δ := by
  induction i using Fin.cases with
  | zero => simpa [normalizedDyadicLift] using hδ
  | succ j =>
    let z := (1/2:ℝ) • dyadicRotation A j.castSucc x
    have hz : ‖z‖ = (1/2:ℝ)*‖x‖ := by simp [z,norm_smul]
    have hg := (abs_norm_sub_norm_le (G j z) z).trans (hv j z)
    rw [hz] at hg
    change |‖(2:ℝ) • A j (G j z)‖ - ‖x‖| ≤ _
    rw [norm_smul,(A j).norm_map]
    rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hg).1],by linarith [(abs_le.mp hg).2]⟩

private theorem iterated_two_eq (f : V → V) (x : V) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_one]
  exact (norm_iteratedFDeriv_fderiv (n := 1)).symm

/-- No factor depending on the number of charts occurs in the first and second jet
errors. The second derivative even gains a factor of two on every corrected patch. -/
theorem normalizedDyadicLift_jets {N : ℕ} (A : Fin N → V ≃ₗᵢ[ℝ] V) (G : Fin N → V → V)
    (hs : ∀ j, ContDiff ℝ ∞ (G j)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ j x, ‖fderiv ℝ (G j) x - Id‖ ≤ δ)
    (hH : ∀ j x, ‖fderiv ℝ (fderiv ℝ (G j)) x‖ ≤ δ) (i : Fin (N + 1)) :
    let F := normalizedDyadicLift A G i
    let O := (dyadicRotation A i).toContinuousLinearEquiv.toContinuousLinearMap
    ContDiff ℝ ∞ F ∧ ∀ x, ‖fderiv ℝ F x - O‖ ≤ δ ∧
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ δ / 2 := by
  induction i using Fin.cases with
  | zero =>
    simp only [normalizedDyadicLift,Fin.cases_zero,dyadicRotation,Fin.induction_zero]
    refine ⟨contDiff_id,fun x => ⟨?_,?_⟩⟩
    · change ‖fderiv ℝ id x - Id‖ ≤ δ
      simpa only [fderiv_id,sub_self,norm_zero] using hδ
    · have he : fderiv ℝ (id : V → V) = fun _ => Id := funext (fun _ => fderiv_id)
      rw [he,fderiv_const_apply,norm_zero]
      linarith
  | succ j =>
    let U := (dyadicRotation A j.castSucc).toContinuousLinearEquiv.toContinuousLinearMap
    let B := (A j).toContinuousLinearEquiv.toContinuousLinearMap
    let L : EndV := (2:ℝ) • B
    let R : EndV := (1/2:ℝ) • U
    have hO : L.comp R =
        (dyadicRotation A j.succ).toContinuousLinearEquiv.toContinuousLinearMap := by
      ext1 v
      change (2:ℝ) • (B ((1/2:ℝ) • U v)) = _
      rw [map_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
      simp only [dyadicRotation,Fin.induction_succ]
      rfl
    have hl : ‖L‖ = 2 := by simp [L,B,norm_smul]
    have hr : ‖R‖ = 1/2 := by simp [R,U,norm_smul]
    let f := G j ∘ R
    have hf : ContDiff ℝ ∞ f := (hs j).comp R.contDiff
    change ContDiff ℝ ∞ (L ∘ f) ∧ ∀ x, _ ∧ _
    refine ⟨L.contDiff.comp hf,fun x => ⟨?_,?_⟩⟩
    · have hder : fderiv ℝ (L ∘ f) x = L.comp ((fderiv ℝ (G j) (R x)).comp R) := by
        rw [fderiv_comp x L.differentiableAt (hf.differentiable (by simp) _),L.fderiv,
          show fderiv ℝ f x = _ from fderiv_comp x ((hs j).differentiable (by simp) _)
            R.differentiableAt,
          R.fderiv]
      change ‖fderiv ℝ (L ∘ f) x - _‖ ≤ _
      have hcomp : L.comp ((fderiv ℝ (G j) (R x)).comp R) - L.comp R =
          L.comp (((fderiv ℝ (G j) (R x)) - Id).comp R) := by
        rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_sub]
      rw [hder,← hO,hcomp]
      calc
        _ ≤ ‖L‖ * ‖((fderiv ℝ (G j) (R x) - Id).comp R)‖ := L.opNorm_comp_le _
        _ ≤ ‖L‖ * (‖fderiv ℝ (G j) (R x) - Id‖ * ‖R‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ (G j) (R x) - Id).opNorm_comp_le R) (norm_nonneg _)
        _ ≤ δ := by rw [hl,hr]; linarith [hD j (R x)]
    · change ‖fderiv ℝ (fderiv ℝ (L ∘ f)) x‖ ≤ _
      rw [← iterated_two_eq]
      have hleft := L.norm_iteratedFDeriv_comp_left (x := x) hf.contDiffAt (n := 2) (by simp)
      have hright : ‖iteratedFDeriv ℝ 2 f x‖ ≤ ‖iteratedFDeriv ℝ 2 (G j) (R x)‖ * ‖R‖^2 := by
        rw [show iteratedFDeriv ℝ 2 f x = _ from R.iteratedFDeriv_comp_right (hs j) x (by simp)]
        simpa using (iteratedFDeriv ℝ 2 (G j) (R x)).norm_compContinuousLinearMap_le (fun _ => R)
      refine hleft.trans ((mul_le_mul_of_nonneg_left hright (norm_nonneg _)).trans ?_)
      rw [hl,hr,iterated_two_eq]
      linarith [hH j (R x)]

end DifferentialGeometry.FourManifold
