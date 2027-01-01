import Continuation.DiracChartTransport.ScalingNeighborhood
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth scaling families with genuine coordinate parameters

The original chart is retained. Only its parameter domain is restricted; the manifold
parameter is expressed through an original boundaryless extended chart.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace OpenPartialHomeomorph

/-- A smooth chart containing the zero parameter admits a jointly smooth scaling family
on genuine normed-space parameters, with one chart-contained neighborhood for the whole
closed time interval. The output map is explicitly the original chart composition. -/
theorem exists_contMDiffOn_scaling_chart_domain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (χ : OpenPartialHomeomorph (M × F) N)
    (hχ : ContMDiffOn (I.prod 𝓘(ℝ, F)) I' ∞ χ χ.source)
    (x₀ : M) (hx : (x₀, 0) ∈ χ.source) {C : Set N} (hC : IsOpen C)
    (hχC : χ (x₀, 0) ∈ C) (a b : ℝ) :
    ∃ Ω : Set (E × F), IsOpen Ω ∧ (extChartAt I x₀ x₀, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ (extChartAt I x₀).target ∧
        ((extChartAt I x₀).symm p.1, p.2) ∈ χ.source) ∧
      ContMDiffOn 𝓘(ℝ, (E × F) × ℝ) I' ∞
        (fun q => χ ((extChartAt I x₀).symm q.1.1, q.2 • q.1.2))
        (Ω ×ˢ Ioo a b) ∧
      ∀ p ∈ Ω, ∀ t ∈ Icc a b,
        ((extChartAt I x₀).symm p.1, t • p.2) ∈ χ.source ∧
        χ ((extChartAt I x₀).symm p.1, t • p.2) ∈ C := by
  obtain ⟨W, hW, hxW, hWs, hWT⟩ :=
    χ.exists_scaling_neighborhood x₀ hx hC hχC (isCompact_Icc (a := a) (b := b))
  let κ := extChartAt I x₀
  let B : Set (E × F) := κ.target ×ˢ univ
  let f : E × F → M × F := fun p => (κ.symm p.1, p.2)
  have hfbase : ContMDiffOn 𝓘(ℝ, E × F) I ∞ (fun p => κ.symm p.1) B :=
    (contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
      (fun _ hp => hp.1)
  have hf : ContMDiffOn 𝓘(ℝ, E × F) (I.prod 𝓘(ℝ, F)) ∞ f B :=
    hfbase.prodMk contDiff_snd.contMDiff.contMDiffOn
  let Ω := B ∩ f ⁻¹' W
  have hΩ : IsOpen Ω := hf.continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target x₀).prod isOpen_univ) hW
  have hxΩ : (κ x₀, 0) ∈ Ω := by
    refine ⟨⟨mem_extChartAt_target x₀, mem_univ _⟩, ?_⟩
    change (κ.symm (κ x₀), 0) ∈ W
    rw [κ.left_inv (mem_extChartAt_source x₀)]
    exact hxW
  have hscaled (p : E × F) (hp : p ∈ Ω) (t : ℝ) (ht : t ∈ Icc a b) :
      (κ.symm p.1, t • p.2) ∈ χ.source ∧ χ (κ.symm p.1, t • p.2) ∈ C :=
    hWT (f p) hp.2 t ht
  refine ⟨Ω, hΩ, hxΩ, fun p hp => ⟨hp.1.1, hWs hp.2⟩, ?_, hscaled⟩
  have hb : ContMDiffOn 𝓘(ℝ, (E × F) × ℝ) I ∞
      (fun q => κ.symm q.1.1) (Ω ×ˢ Ioo a b) :=
    (contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.fst.contMDiff.contMDiffOn
      (fun _ hq => hq.1.1.1)
  have hv : ContDiff ℝ ∞ (fun q : (E × F) × ℝ => q.2 • q.1.2) :=
    contDiff_snd.smul contDiff_fst.snd
  exact hχ.comp (hb.prodMk hv.contMDiff.contMDiffOn)
    (fun q hq => (hscaled q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)).1)

end OpenPartialHomeomorph
