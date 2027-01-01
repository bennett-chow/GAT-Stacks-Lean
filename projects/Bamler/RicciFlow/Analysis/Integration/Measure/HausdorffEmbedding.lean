/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.HausdorffLocalComparison

/-! # Hausdorff area of an embedding with vanishing local distortion -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [LindelofSpace X]

/-- A measurable embedding with arbitrarily small local distance distortion
preserves the exact normalized Hausdorff measure on its image. A fixed power of
the distortion is allowed, avoiding an unnecessary root selection. -/
theorem comap_euclideanHausdorffMeasure_eq_of_locally_almost_isometry
    {f : X → Y} (hf : MeasurableEmbedding f) (a d : ℕ)
    (hlocal : ∀ K : ℝ≥0, 1 < K → ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U,
        edist (f x) (f y) ≤ (K : ℝ≥0∞) ^ a * edist x y ∧
        edist x y ≤ (K : ℝ≥0∞) ^ a * edist (f x) (f y)) :
    (Measure.euclideanHausdorffMeasure d : Measure Y).comap f =
      (Measure.euclideanHausdorffMeasure d : Measure X) := by
  classical
  have hb (K : ℝ≥0) (hK : 1 < K) (p : X) :
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ S : Set X, S ⊆ U →
        Measure.euclideanHausdorffMeasure d (f '' S) ≤
            (K : ℝ≥0∞) ^ (a * d) * Measure.euclideanHausdorffMeasure d S ∧
          Measure.euclideanHausdorffMeasure d S ≤
            (K : ℝ≥0∞) ^ (a * d) * Measure.euclideanHausdorffMeasure d (f '' S) := by
    let : Nonempty X := ⟨p⟩
    obtain ⟨U, hU, hp, hd⟩ := hlocal K hK p
    have hL : LipschitzOnWith (K ^ a) f U := by
      intro x hx y hy
      simpa only [ENNReal.coe_pow] using (hd x hx y hy).1
    have hi (x : X) : Function.invFun f (f x) = x := Function.leftInverse_invFun hf.injective x
    have hL' : LipschitzOnWith (K ^ a) (Function.invFun f) (f '' U) := by
      rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
      rw [hi u, hi v]
      simpa only [ENNReal.coe_pow] using (hd u hu v hv).2
    refine ⟨U, hU, hp, ?_⟩
    intro S hS
    have h1 := euclideanHausdorffMeasure_image_le_of_lipschitzOn (hL.mono hS) d
    have h2 := euclideanHausdorffMeasure_image_le_of_lipschitzOn
      (hL'.mono (image_mono hS)) d
    simpa only [image_image, hi, image_id, image_id', ENNReal.coe_pow, ← pow_mul] using
      And.intro h1 h2
  apply le_antisymm
  · apply le_of_locally_restrict_le_smul_pow (a * d)
    intro K hK p
    obtain ⟨U, hU, hp, h⟩ := hb K hK p
    refine ⟨U, hU, hp, Measure.le_iff.mpr ?_⟩
    intro S hS
    rw [Measure.restrict_apply hS, hf.comap_apply, Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply hS]
    exact (h (S ∩ U) inter_subset_right).1
  · apply le_of_locally_restrict_le_smul_pow (a * d)
    intro K hK p
    obtain ⟨U, hU, hp, h⟩ := hb K hK p
    refine ⟨U, hU, hp, Measure.le_iff.mpr ?_⟩
    intro S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply hS, hf.comap_apply]
    exact (h (S ∩ U) inter_subset_right).2

/-- The same identification as a pushforward to the actual image, with the
ambient Hausdorff measure restricted to that image. -/
theorem map_euclideanHausdorffMeasure_eq_restrict_of_locally_almost_isometry
    {f : X → Y} (hf : MeasurableEmbedding f) (a d : ℕ)
    (hlocal : ∀ K : ℝ≥0, 1 < K → ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U,
        edist (f x) (f y) ≤ (K : ℝ≥0∞) ^ a * edist x y ∧
        edist x y ≤ (K : ℝ≥0∞) ^ a * edist (f x) (f y)) :
    (Measure.euclideanHausdorffMeasure d : Measure X).map f =
      (Measure.euclideanHausdorffMeasure d : Measure Y).restrict (range f) := by
  rw [← comap_euclideanHausdorffMeasure_eq_of_locally_almost_isometry hf a d hlocal,
    hf.map_comap]

end RicciFlow.Analysis.Integration.Measure
