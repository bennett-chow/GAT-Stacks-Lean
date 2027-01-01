/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Normalized
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.OriginalShells

/-! Exact Cartesian cover maps for the dyadically corrected quotient charts. -/
noncomputable section
open Set Manifold Metric Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] {N : ℕ}
  {Q : Fin (N + 1) → RoundSphereQuotient V 3}
  {e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × (Q i).Q) M ∞} {δ : ℝ}
  (H : ∀ j : Fin N, DyadicShellGauge (Q j.castSucc) (Q j.succ) (e j.castSucc) (e j.succ) δ)

private theorem half_scale (α : ℕ) (j : Fin N) :
    dyadicRadius (α + j.succ.val) = dyadicRadius (α + j.castSucc.val)/2 := by
  change (1/2:ℝ)^(α+(j.val+1)) = (1/2:ℝ)^(α+j.val)/2
  rw [← Nat.add_assoc,pow_succ]; ring

/-- Exact accumulated changes of quotient cylinder lift to a single scaled orthogonal
map even if the independently selected local models differ at every step. -/
theorem dyadicShellParameter_cover (α : ℕ) (i : Fin (N + 1)) {x : V} (hx : x ≠ 0) :
    let D := roundShellDilation (Q 0) (dyadicRadius α)⁻¹ (inv_pos.mpr (dyadicRadius_pos _))
    let A := fun j => (H j).orthogonal
    dyadicShellParameter (X := fun k => positiveRadius × (Q k).Q)
      (fun j => (H j).step) D i (roundShellCover (Q 0) x) =
      roundShellCover (Q i) ((dyadicRadius (α+i))⁻¹ • dyadicRotation A i x) := by
  intro D A
  induction i using Fin.induction with
  | zero =>
    simpa [dyadicShellParameter,dyadicRotation,D] using roundShellDilation_cover (Q 0)
      (inv_pos.mpr (dyadicRadius_pos α)) hx
  | succ j ih =>
    change (H j).step (dyadicShellParameter (X := fun k => positiveRadius × (Q k).Q)
      (fun k => (H k).step) D j.castSucc
      (roundShellCover (Q 0) x)) = _
    rw [ih,(H j).step_cover _ (smul_ne_zero (inv_pos.mpr (dyadicRadius_pos _)).ne'
      (by simpa using hx))]
    apply congrArg (roundShellCover (Q j.succ))
    simp only [map_smul,half_scale,dyadicRotation,Fin.induction_succ]
    change (2:ℕ) • ((dyadicRadius (α+j.castSucc))⁻¹ • _) =
      (dyadicRadius (α+j.castSucc)/2)⁻¹ • _
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 1
    push_cast
    ring

/-- The normalized Cartesian lift of each corrected local chart represents its actual
quotient parameter at every nonzero physical point. -/
theorem correctedDyadicShellParameter_cover (α : ℕ) (i : Fin (N + 1)) {x : V} (hx : x ≠ 0) :
    let D := roundShellDilation (Q 0) (dyadicRadius α)⁻¹ (inv_pos.mpr (dyadicRadius_pos _))
    let A := fun j => (H j).orthogonal
    let G := fun j => (H j).lift.toFun
    correctedDyadicShellParameter (X := fun k => positiveRadius × (Q k).Q)
      (fun j => (H j).step) D (fun j => (H j).correction) i
      (roundShellCover (Q 0) x) =
      roundShellCover (Q i) (normalizedDyadicLift A G i ((dyadicRadius (α+i))⁻¹ • x)) := by
  intro D A G
  induction i using Fin.cases with
  | zero =>
    simpa [correctedDyadicShellParameter,normalizedDyadicLift,D] using roundShellDilation_cover
      (Q 0) (inv_pos.mpr (dyadicRadius_pos α)) hx
  | succ j =>
    let O := dyadicRotation A j.castSucc
    let z := (dyadicRadius (α+j.castSucc))⁻¹ • O x
    have hz : z ≠ 0 := smul_ne_zero (inv_pos.mpr (dyadicRadius_pos _)).ne' (by simpa using hx)
    change (H j).step ((H j).correction (dyadicShellParameter
      (X := fun k => positiveRadius × (Q k).Q)
      (fun k => (H k).step) D j.castSucc
      (roundShellCover (Q 0) x))) = _
    rw [dyadicShellParameter_cover H α j.castSucc hx]
    change (H j).step ((H j).correction (roundShellCover (Q j.castSucc) z)) = _
    have hgz : (H j).lift z ≠ 0 := fun he => hz ((H j).lift.injective (he.trans (H j).origin.symm))
    rw [(H j).correct_cover z hz,(H j).step_cover _ hgz]
    have hscale : (1/2:ℝ) • O ((dyadicRadius (α+j.succ))⁻¹ • x) = z := by
      rw [map_smul,smul_smul,half_scale]
      congr 1
      ring
    change roundShellCover _ ((2:ℕ) • A j (G j z)) =
      roundShellCover _ ((2:ℝ) • A j (G j ((1/2:ℝ) • O ((dyadicRadius (α+j.succ))⁻¹ • x))))
    rw [hscale]
    norm_cast

end DifferentialGeometry.FourManifold
