/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.OutwardParameters
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Normalized

/-! Physical Cartesian lifts for the corrected charts along an infinite quotient end. -/
noncomputable section
open Manifold Metric Set
open scoped ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "Id" => ContinuousLinearMap.id ℝ V
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {Q : RoundSphereQuotient V 3}
  {e : ℕ → PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {δ : ℕ → ℝ}
  (H : ∀ i, DyadicShellGauge Q Q (e (i + 1)) (e i) (δ i))

def outwardRotation : ℕ → V ≃ₗᵢ[ℝ] V
  | 0 => LinearIsometryEquiv.refl ℝ V
  | i+1 => (outwardRotation i).trans (H i).orthogonal.symm

def outwardLocalLift (i : ℕ) (x : V) : V :=
  (2:ℝ) • (H i).orthogonal ((H i).lift ((1/2:ℝ) • outwardRotation H (i+1) x))

/-- One exact rotation and one supported displacement control all first and second
derivatives of the lifted change of coordinates, uniformly in the number of preceding shells. -/
theorem outwardLocalLift_jets (i : ℕ) (hδ : 0 ≤ δ i) :
    ∃ O : V ≃ₗᵢ[ℝ] V, ContDiff ℝ ∞ (outwardLocalLift H i) ∧ ∀ x,
      ‖fderiv ℝ (outwardLocalLift H i) x - O.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ i ∧
      ‖fderiv ℝ (fderiv ℝ (outwardLocalLift H i)) x‖ ≤ δ i / 2 := by
  let A : Fin 2 → V ≃ₗᵢ[ℝ] V := Fin.cases (outwardRotation H (i+1)) (fun _ => (H i).orthogonal)
  let G (_ : Fin 2) := ((H i).lift : V → V)
  exact ⟨dyadicRotation A (Fin.last 2),normalizedDyadicLift_jets A G
    (fun _ => (H i).lift.contMDiff.contDiff) hδ (fun _ => (H i).derivative)
    (fun _ => (H i).hessian) (Fin.last 2)⟩

variable {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hd : ∀ i, s (i + 1) = 2 * s i)

include hd

theorem outwardShellParameter_cover (i : ℕ) {x : V} (hx : x ≠ 0) :
    outwardShellParameter H (roundShellDilation Q (s 0)⁻¹ (inv_pos.mpr (hs 0))) i
      (roundShellCover Q x) = roundShellCover Q ((s i)⁻¹ • outwardRotation H i x) := by
  induction i with
  | zero => exact roundShellDilation_cover Q (inv_pos.mpr (hs 0)) hx
  | succ i ih =>
    apply (H i).step.injective
    change (H i).step ((H i).step.symm _) = _
    rw [(H i).step.apply_symm_apply]
    change outwardShellParameter H _ i (roundShellCover Q x) = (H i).step (roundShellCover Q _)
    rw [ih,(H i).step_cover _
      (smul_ne_zero (inv_pos.mpr (hs _)).ne' (by simpa using hx))]
    apply congrArg (roundShellCover Q)
    rw [map_smul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hd]
    change _ = _ • (H i).orthogonal ((H i).orthogonal.symm (outwardRotation H i x))
    rw [(H i).orthogonal.apply_symm_apply]
    congr 1
    push_cast
    ring

theorem correctedOutwardParameter_cover (i : ℕ) {x : V} (hx : x ≠ 0) :
    correctedOutwardParameter H (roundShellDilation Q (s 0)⁻¹ (inv_pos.mpr (hs 0))) i
      (roundShellCover Q x) = roundShellCover Q (outwardLocalLift H i ((s i)⁻¹ • x)) := by
  let u := (s (i+1))⁻¹ • outwardRotation H (i+1) x
  have hu : u ≠ 0 := smul_ne_zero (inv_pos.mpr (hs _)).ne' (by simpa using hx)
  have hG : (H i).lift u ≠ 0 := fun h => hu ((H i).lift.injective (h.trans (H i).origin.symm))
  change (H i).step ((H i).correction (outwardShellParameter H _ (i+1) _)) = _
  rw [outwardShellParameter_cover H hs hd _ hx]
  change (H i).step ((H i).correction (roundShellCover Q u)) = _
  rw [(H i).correct_cover _ hu,(H i).step_cover _ hG]
  have hx' : (1/2:ℝ) • outwardRotation H (i+1) ((s i)⁻¹ • x) = u := by
    dsimp [u]; rw [map_smul,smul_smul,hd]; congr 1; ring
  dsimp only [outwardLocalLift]
  rw [hx',← Nat.cast_smul_eq_nsmul ℝ]
  norm_cast

end DifferentialGeometry.FourManifold
