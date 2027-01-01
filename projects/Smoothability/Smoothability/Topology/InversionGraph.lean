/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PuncturedChart
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Closedness of the inversion gluing relation

Near a pair of points away from the two centers, both coordinate radii are
bounded below. Inversion bounds the first radius above as well. The local
graph therefore lies in the continuous image of a compact annulus.
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter Metric

namespace Smoothability

universe u
variable {E M N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [TopologicalSpace N]

omit [InnerProductSpace ℝ E] in
private theorem exists_open_norm_lower_bound [T2Space M]
    (f : C(E, M)) (x : M) (hx : x ≠ f 0) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∃ r : ℝ, 0 < r ∧
      ∀ v : E, f v ∈ W → r ≤ ‖v‖ := by
  obtain ⟨W, O, hW, hO, hxW, h0O, hdisj⟩ := t2_separation hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (f.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds h0O))
  refine ⟨W, hW, hxW, r, hr, ?_⟩
  intro v hv
  by_contra! hvr
  have hvo : f v ∈ O := hball (by simpa only [mem_ball, dist_zero_right] using hvr)
  exact Set.disjoint_left.mp hdisj hv hvo

omit [InnerProductSpace ℝ E] in
private theorem isCompact_puncturedAnnulus [ProperSpace E] (r R : ℝ) (hr : 0 < r) :
    IsCompact {v : ↥({0}ᶜ : Set E) | r ≤ ‖(v : E)‖ ∧ ‖(v : E)‖ ≤ R} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' {v : ↥({0}ᶜ : Set E) | r ≤ ‖(v : E)‖ ∧ ‖(v : E)‖ ≤ R} =
      {v : E | r ≤ ‖v‖ ∧ ‖v‖ ≤ R} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hv
      refine ⟨⟨v, ?_⟩, hv, rfl⟩
      exact norm_pos_iff.mp (hr.trans_le hv.1)
  rw [he]
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro v hv
  exact mem_closedBall_zero_iff.mpr hv.2

/-- The inversion correspondence is closed in the product of the two punctured spaces.
Only continuity and injectivity of the coordinate maps are used. -/
theorem isClosed_range_punctured_inversion [ProperSpace E] [T2Space M] [T2Space N]
    (f : C(E, M)) (hf : Function.Injective f) (g : C(E, N)) (hg : Function.Injective g) :
    IsClosed (range fun v : ↥({0}ᶜ : Set E) =>
      (puncturedChartMap f hf v, puncturedChartMap g hg (puncturedInversionHomeomorph v))) := by
  let F : C(↥({0}ᶜ : Set E), ↥({f 0}ᶜ : Set M) × ↥({g 0}ᶜ : Set N)) :=
    ⟨fun v => (puncturedChartMap f hf v,
      puncturedChartMap g hg (puncturedInversionHomeomorph v)),
      (puncturedChartMap f hf).continuous.prodMk
        ((puncturedChartMap g hg).continuous.comp puncturedInversionHomeomorph.continuous)⟩
  change IsClosed (range F)
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨W, hW, hpW, r, hr, hfr⟩ :=
    exists_open_norm_lower_bound f p.1 p.1.property
  obtain ⟨Z, hZ, hpZ, s, hs, hgs⟩ :=
    exists_open_norm_lower_bound g p.2 p.2.property
  let K : Set ↥({0}ᶜ : Set E) := {v | r ≤ ‖(v : E)‖ ∧ ‖(v : E)‖ ≤ 1 / s}
  have hK : IsCompact K := isCompact_puncturedAnnulus r (1 / s) hr
  have himage : IsClosed (F '' K) := (hK.image F.continuous).isClosed
  have hlocal : ∀ v : ↥({0}ᶜ : Set E), f v ∈ W →
      g (puncturedInversionHomeomorph v : E) ∈ Z → v ∈ K := by
    intro v hvW hvZ
    refine ⟨hfr v hvW, ?_⟩
    have hbound := hgs (puncturedInversionHomeomorph v : E) hvZ
    rw [norm_puncturedInversionHomeomorph] at hbound
    have hn : 0 < ‖(v : E)‖ := norm_pos_iff.mpr v.property
    apply (le_div_iff₀ hs).mpr
    have hmul := (le_div_iff₀ hn).mp hbound
    simpa only [mul_comm] using hmul
  have hpimage : p ∈ F '' K := by
    by_contra hnot
    let A : Set (↥({f 0}ᶜ : Set M) × ↥({g 0}ᶜ : Set N)) :=
      (Subtype.val ⁻¹' W) ×ˢ (Subtype.val ⁻¹' Z)
    have hA : A ∈ 𝓝 p :=
      ((hW.preimage continuous_subtype_val).prod
        (hZ.preimage continuous_subtype_val)).mem_nhds ⟨hpW, hpZ⟩
    obtain ⟨z, hzA, hzrange⟩ := mem_closure_iff_nhds.mp hp
      (A ∩ (F '' K)ᶜ) (inter_mem hA (himage.compl_mem_nhds hnot))
    obtain ⟨v, rfl⟩ := hzrange
    exact hzA.2 ⟨v, hlocal v hzA.1.1 hzA.1.2, rfl⟩
  exact image_subset_range F K hpimage

/-- Consequently the overlap graph for the actual coordinate-inversion gluing is closed. -/
theorem isClosed_overlapGraph_inversion [ProperSpace E] [T2Space M] [T2Space N]
    (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g) :
    IsClosed (OpenGluing.overlapGraph (inversionGluingHomeomorph f hf g hg)) := by
  have he : OpenGluing.overlapGraph (inversionGluingHomeomorph f hf g hg) =
      range (fun v : ↥({0}ᶜ : Set E) =>
        (puncturedChartMap f hf.injective v,
          puncturedChartMap g hg.injective (puncturedInversionHomeomorph v))) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := (puncturedChartHomeomorph f hf).surjective w
      exact ⟨v, by simp only [inversionGluingHomeomorph_apply_chart,
        coe_puncturedChartHomeomorph]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨puncturedChartHomeomorph f hf v, by
        simp only [inversionGluingHomeomorph_apply_chart, coe_puncturedChartHomeomorph]⟩
  rw [he]
  exact isClosed_range_punctured_inversion f hf.injective g hg.injective

end Smoothability
