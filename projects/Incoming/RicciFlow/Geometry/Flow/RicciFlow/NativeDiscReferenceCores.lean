/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGaugeRestriction

/-! # Real metric bounds on compact chart cores -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A fixed positive reference form in ambient coordinates has
common bounds on each finite family of compact cores. -/
def nativeDiscReferenceCoresContract : Prop :=
  ∀ {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U K : X → Set E) (h : X → E → E →L[ℝ] E →L[ℝ] ℝ) (j : Y → X),
    (range j).Finite → (∀ p, IsCompact (K p) ∧ K p ⊆ U p) →
    (∀ p, ContinuousOn (h p) (U p) ∧ ∀ z ∈ U p, ∀ v, v ≠ 0 → 0 < h p z v v) →
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ ∀ x, ∀ z ∈ K (j x), ∀ v,
      m * ‖v‖ ^ 2 ≤ h (j x) z v v ∧ h (j x) z v v ≤ M * ‖v‖ ^ 2

/-- The same unit sphere works for all ranges of the selected
charts. Its product with the compact union may be empty. -/
theorem native_disc_reference_cores : nativeDiscReferenceCoresContract := by
  intro X Y E _ _ _ U K h j hj hk hh
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let Z := ⋃ p ∈ range j, h p '' K p
  have hz : IsCompact Z := hj.isCompact_biUnion fun p _ =>
    (hk p).1.image_of_continuousOn ((hh p).1.mono (hk p).2)
  let f := fun a : (E →L[ℝ] E →L[ℝ] ℝ) × E => a.1 a.2 a.2
  have hf : Continuous f := (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have hc := hz.prod (isCompact_sphere (0 : E) 1)
  have hp : ∀ t ∈ Z ×ˢ sphere (0 : E) 1, 0 < f t := by
    intro t ht
    obtain ⟨p, _, z, h₁, he⟩ := mem_iUnion₂.mp ht.1
    have hv := mem_sphere_zero_iff_norm.mp ht.2
    have hv' : t.2 ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    change 0 < t.1 t.2 t.2
    rw [← he]
    exact (hh p).2 _ ((hk p).2 h₁) _ hv'
  obtain ⟨m, hm, hlo⟩ := hc.exists_forall_le' hf.continuousOn hp
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨m, max M 0, hm, le_max_right _ _, ?_⟩
  intro x z h₁ v
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hn := norm_ne_zero_iff.mpr hv
  have hw : w ∈ sphere (0 : E) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hmem : (h (j x) z, w) ∈ Z ×ˢ sphere (0 : E) 1 :=
    ⟨mem_iUnion₂.mpr ⟨j x, mem_range_self x, z, h₁, rfl⟩, hw⟩
  have hu : f (h (j x) z, w) ≤ max M 0 :=
    (le_abs_self _).trans ((hM _ hmem).trans (le_max_left _ _))
  have he : h (j x) z v v = f (h (j x) z, w) * ‖v‖ ^ 2 := by
    calc
      _ = h (j x) z (‖v‖ • w) (‖v‖ • w) := by
        rw [show ‖v‖ • w = v from smul_inv_smul₀ hn v]
      _ = _ := by
        simp only [f, map_smul, smul_apply, smul_eq_mul]
        ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (hlo _ hmem) (sq_nonneg _),
    mul_le_mul_of_nonneg_right hu (sq_nonneg _)⟩

end DifferentialGeometry.PDE.RicciFlow
end
