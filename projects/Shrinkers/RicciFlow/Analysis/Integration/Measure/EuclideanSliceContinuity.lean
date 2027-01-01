/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EuclideanSlice
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Continuity of integrals of compactly supported Euclidean slices -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace RicciFlow.Analysis.Integration.Measure
private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩


/-- Compact support projects to a single compact set containing every slice support. -/
theorem hasCompactSupport_euclideanSlice {n : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hc : HasCompactSupport F) (s : ℝ) :
    HasCompactSupport (fun z : EuclideanSpace ℝ (Fin n) => F (euclideanSlice s z)) := by
  let tail : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm ((euclideanHeadTail n y).2)
  have ht : Continuous tail := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_snd.comp (euclideanHeadTail n).continuous)
  apply HasCompactSupport.intro (hc.image ht)
  intro z hz
  by_contra h
  exact hz ⟨euclideanSlice s z, subset_tsupport F h, rfl⟩

/-- Every slice of a continuous compactly supported Euclidean function is integrable. -/
theorem integrable_euclideanSlice {n : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hF : Continuous F) (hc : HasCompactSupport F)
    (s : ℝ) : Integrable (fun z : EuclideanSpace ℝ (Fin n) => F (euclideanSlice s z)) :=
  (hF.comp (contDiff_euclideanSlice s).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_euclideanSlice hc s)

/-- Continuous compactly supported functions have continuous integrals along
fixed-level Euclidean slices. One compact projection controls every slice. -/
theorem continuous_integral_euclideanSlice {n : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Continuous (fun s : ℝ => ∫ z : EuclideanSpace ℝ (Fin n), F (euclideanSlice s z)) := by
  let tail : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm ((euclideanHeadTail n y).2)
  have ht : Continuous tail := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_snd.comp (euclideanHeadTail n).continuous)
  let K := tail '' tsupport F
  have hK : IsCompact K := hc.image ht
  have hp := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun s z => F (euclideanSlice s z))
    (hF.comp (continuous_euclideanSlice_uncurry n)) hK
  convert hp using 1
  funext s
  rw [← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ K)
  intro z hz
  by_contra h
  apply hz.2
  exact ⟨euclideanSlice s z, subset_tsupport F h, rfl⟩

end RicciFlow.Analysis.Integration.Measure
