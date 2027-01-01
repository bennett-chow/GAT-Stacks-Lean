/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentOrthonormalFrame
public import Smoothability.Kummer.SurfaceVolume
public import Smoothability.LinearAlgebra.HermitianVolumeBasis
public import Smoothability.Topology.BundleAlternatingEvaluation
public import Smoothability.Topology.VectorBundleSection

/-! # Positive-volume orthonormal frames of the original Kummer tangent bundle

A continuous unit phase makes the actual holomorphic volume positive real on every frame,
while retaining the original Hermitian metric, chart domains and tangent fibre topology.
-/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Smoothability.Kummer

local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

private def chartOrthonormalBasis (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    Module.Basis (Fin 2) ℂ (TangentSpace IC x) :=
  hermitianGramSchmidtBasis (surfaceTangentHermitianCore x)
    ((Module.Basis.finTwoProd ℂ).map
      ((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).linearEquivAt ℂ x hx).symm)

private theorem chartOrthonormalBasis_apply (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (i : Fin 2) :
    chartOrthonormalBasis a x hx i = surfaceTangentOrthonormalFrame a i x :=
  (surfaceTangentOrthonormalFrame_eq_basis a x hx i).symm

private theorem chartOrthonormalBasis_coe (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    (chartOrthonormalBasis a x hx : Fin 2 → TangentSpace IC x) =
      fun i => surfaceTangentOrthonormalFrame a i x :=
  funext (chartOrthonormalBasis_apply a x hx)

private theorem volume_alternating_ne_zero (x : Surface) :
    (surfaceVolumeForm x).toAlternatingMap ≠ 0 := by
  intro h
  apply surfaceVolumeForm_ne_zero x
  exact ContinuousAlternatingMap.toAlternatingMap_injective h

/-- Evaluation of the original holomorphic volume on the actual Hermitian orthonormal frame. -/
@[expose] def surfaceTangentOrthonormalVolume (a x : Surface) : ℂ :=
  surfaceVolumeForm x (fun i => surfaceTangentOrthonormalFrame a i x)

/-- The actual volume coefficient never vanishes on its original chart domain. -/
theorem surfaceTangentOrthonormalVolume_ne_zero (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceTangentOrthonormalVolume a x ≠ 0 := by
  have h := ((surfaceVolumeForm x).toAlternatingMap.map_basis_ne_zero_iff
    (chartOrthonormalBasis a x hx)).2 (volume_alternating_ne_zero x)
  change surfaceVolumeForm x (chartOrthonormalBasis a x hx) ≠ 0 at h
  rw [chartOrthonormalBasis_coe] at h
  exact h

/-- The actual volume coefficient varies continuously on the original tangent chart domain. -/
theorem surfaceTangentOrthonormalVolume_continuousOn (a : Surface) :
    ContinuousOn (surfaceTangentOrthonormalVolume a)
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet :=
  continuousOn_bundleAlternating_eval surfaceVolumeForm_isHolomorphic.continuous.continuousOn
    (fun i => (surfaceTangentOrthonormalFrame_contMDiffOn a i).continuousOn)

/-- The actual orthonormal basis with positive real value of the original volume form. -/
def surfaceTangentPositiveVolumeBasis (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    Module.Basis (Fin 2) ℂ (TangentSpace IC x) :=
  complexPositiveVolumeBasis (surfaceVolumeForm x).toAlternatingMap
    (volume_alternating_ne_zero x) (chartOrthonormalBasis a x hx)

/-- The actual positive-volume local frame, defined by the displayed unit phase. -/
@[expose] def surfaceTangentPositiveVolumeFrame (a : Surface) (i : Fin 2) (x : Surface) :
    TangentSpace IC x :=
  if i = 0 then surfaceTangentOrthonormalFrame a 0 x else
    complexPositivePhase (surfaceTangentOrthonormalVolume a x) •
      surfaceTangentOrthonormalFrame a 1 x

/-- The local section family is exactly the constructed basis on the original chart domain. -/
theorem surfaceTangentPositiveVolumeFrame_eq_basis (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (i : Fin 2) :
    surfaceTangentPositiveVolumeFrame a i x = surfaceTangentPositiveVolumeBasis a x hx i := by
  have he : (surfaceVolumeForm x).toAlternatingMap (chartOrthonormalBasis a x hx) =
      surfaceTangentOrthonormalVolume a x := by
    change surfaceVolumeForm x (chartOrthonormalBasis a x hx) = _
    rw [chartOrthonormalBasis_coe]
    rfl
  fin_cases i <;>
    simp [surfaceTangentPositiveVolumeFrame, surfaceTangentPositiveVolumeBasis,
      complexPositiveVolumeBasis_zero, complexPositiveVolumeBasis_one,
      chartOrthonormalBasis_apply, he]

/-- The new basis retains the identity Gram matrix for the original Hermitian form. -/
theorem surfaceTangentPositiveVolumeBasis_inner (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (i j : Fin 2) :
    (surfaceTangentHermitianCore x).inner (surfaceTangentPositiveVolumeBasis a x hx i)
      (surfaceTangentPositiveVolumeBasis a x hx j) = if i = j then 1 else 0 := by
  apply complexPositiveVolumeBasis_inner
  intro k l
  simpa only [chartOrthonormalBasis_apply] using
    surfaceTangentOrthonormalFrame_inner a x hx k l

/-- The actual volume of the normalized basis is the magnitude of the original frame's volume. -/
theorem surfaceTangentPositiveVolumeBasis_volume (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceVolumeForm x (surfaceTangentPositiveVolumeBasis a x hx) =
      (‖surfaceTangentOrthonormalVolume a x‖ : ℂ) := by
  have h := complexPositiveVolumeBasis_volume (surfaceVolumeForm x).toAlternatingMap
    (volume_alternating_ne_zero x) (chartOrthonormalBasis a x hx)
  change surfaceVolumeForm x (surfaceTangentPositiveVolumeBasis a x hx) =
    (‖surfaceVolumeForm x (chartOrthonormalBasis a x hx)‖ : ℂ) at h
  rw [chartOrthonormalBasis_coe] at h
  exact h

/-- Its real volume is strictly positive. -/
theorem surfaceTangentPositiveVolumeBasis_volume_pos (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    0 < (surfaceVolumeForm x (surfaceTangentPositiveVolumeBasis a x hx)).re := by
  rw [surfaceTangentPositiveVolumeBasis_volume, Complex.ofReal_re]
  exact norm_pos_iff.mpr (surfaceTangentOrthonormalVolume_ne_zero a x hx)

/-- The phase-normalized frame is continuous in the original tangent-bundle topology. -/
theorem surfaceTangentPositiveVolumeFrame_continuousOn (a : Surface) (i : Fin 2) :
    ContinuousOn (fun x => TotalSpace.mk' (ℂ × ℂ) x
      (surfaceTangentPositiveVolumeFrame a i x))
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  have hp : ContinuousOn (fun x => complexPositivePhase (surfaceTangentOrthonormalVolume a x))
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
    intro x hx
    exact (continuousAt_complexPositivePhase _
      (surfaceTangentOrthonormalVolume_ne_zero a x hx)).comp_continuousWithinAt
        (surfaceTangentOrthonormalVolume_continuousOn a x hx)
  fin_cases i
  · simpa [surfaceTangentPositiveVolumeFrame] using
      (surfaceTangentOrthonormalFrame_contMDiffOn a 0).continuousOn
  · simpa [surfaceTangentPositiveVolumeFrame] using continuousOn_smul_section hp
      (surfaceTangentOrthonormalFrame_contMDiffOn a 1).continuousOn

/-- Actual positive-volume orthonormal bases have determinant-one coordinate changes. -/
theorem surfaceTangentPositiveVolumeBasis_det (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    (surfaceTangentPositiveVolumeBasis b x hb).det
      (surfaceTangentPositiveVolumeBasis a x ha) = 1 := by
  apply complexPositiveVolumeBasis_det (surfaceTangentHermitianCore x)
  · intro i j
    simpa only [chartOrthonormalBasis_apply] using surfaceTangentOrthonormalFrame_inner b x hb i j
  · intro i j
    simpa only [chartOrthonormalBasis_apply] using surfaceTangentOrthonormalFrame_inner a x ha i j

end Smoothability.Kummer
