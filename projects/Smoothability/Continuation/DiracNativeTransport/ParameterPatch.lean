import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Original chart patches carrying prescribed normed parameters -/

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace OpenPartialHomeomorph

/-- A neighborhood in original extended-chart coordinates gives an open image patch
of the same supplied chart. Its inverse parameters are jointly smooth when the
given chart inverse is smooth. No new normal chart or inverse is chosen. -/
theorem exists_extChart_parameter_patch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (χ : OpenPartialHomeomorph (M × F) N)
    (hχ : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞ χ.symm χ.target)
    (x₀ : M) (hx : (x₀, 0) ∈ χ.source)
    {Ω : Set (E × F)} (hΩ : IsOpen Ω) (hxΩ : (extChartAt I x₀ x₀, 0) ∈ Ω) :
    ∃ T : Set N, IsOpen T ∧ χ (x₀, 0) ∈ T ∧ T ⊆ χ.target ∧
      (∀ q ∈ T, (χ.symm q).1 ∈ (extChartAt I x₀).source ∧
        (extChartAt I x₀ (χ.symm q).1, (χ.symm q).2) ∈ Ω) ∧
      ContMDiffOn I' 𝓘(ℝ, E × F) ∞
        (fun q => (extChartAt I x₀ (χ.symm q).1, (χ.symm q).2)) T := by
  let κ := extChartAt I x₀
  let B : Set (M × F) := κ.source ×ˢ univ
  let f : M × F → E × F := fun p => (κ p.1, p.2)
  have hκ : ContMDiffOn I 𝓘(ℝ, E) ∞ κ κ.source := by
    simpa only [κ, extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞))
  have hfbase : ContMDiffOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, E) ∞
      (fun p : M × F => κ p.1) B :=
    hκ.comp contMDiff_fst.contMDiffOn (fun _ hp => hp.1)
  have hf : ContMDiffOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, E × F) ∞ f B :=
    hfbase.prodMk_space contMDiff_snd.contMDiffOn
  let W := χ.source ∩ (B ∩ f ⁻¹' Ω)
  have hW : IsOpen W := χ.open_source.inter
    (hf.continuousOn.isOpen_inter_preimage
      ((isOpen_extChartAt_source x₀).prod isOpen_univ) hΩ)
  have hxW : (x₀, (0 : F)) ∈ W :=
    ⟨hx, ⟨⟨mem_extChartAt_source x₀, mem_univ _⟩, hxΩ⟩⟩
  let T := χ '' W
  have hTs : T ⊆ χ.target := by
    rintro q ⟨p, hp, rfl⟩
    exact χ.map_source hp.1
  have hTi (q : N) (hq : q ∈ T) : χ.symm q ∈ W := by
    obtain ⟨p, hp, rfl⟩ := hq
    rwa [χ.left_inv hp.1]
  refine ⟨T, χ.isOpen_image_of_subset_source hW inter_subset_left,
    mem_image_of_mem χ hxW, hTs, ?_, ?_⟩
  · intro q hq
    exact ⟨(hTi q hq).2.1.1, (hTi q hq).2.2⟩
  · exact hf.comp (hχ.mono hTs) (fun q hq => (hTi q hq).2.1)

end OpenPartialHomeomorph
