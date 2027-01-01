/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRoundDistances
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Four linearly independent spherical samples in every open angular patch -/
noncomputable section
open Set Filter Topology
open DifferentialGeometry
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- Every nonempty open patch of the unit sphere spans the ambient real
vector space. Normalizing points near a chosen patch point exhibits an
ambient neighborhood inside the linear span. -/
theorem span_unit_sphere_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (Metric.sphere (0 : E) 1)) (hU : IsOpen U) (hne : U.Nonempty) :
    Submodule.span ℝ (Subtype.val '' U) = ⊤ := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨V,hV,hpre⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU
  have hpV : (p : E) ∈ V := by rwa [← hpre] at hp
  have hp0 : (p : E) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hn : ContinuousAt NormedSpace.normalize (p : E) :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hp0)).smul continuousAt_id
  have hpn : NormedSpace.normalize (p : E) = p := by
    simp [NormedSpace.normalize, norm_eq_of_mem_sphere p]
  have hv := hn (hpn ▸ hV.mem_nhds hpV)
  let W := Submodule.span ℝ (Subtype.val '' U)
  apply W.eq_top_of_nonempty_interior'
  refine ⟨(p : E), mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hv, isOpen_ne.mem_nhds hp0] with y hy hy₀
  have hys : NormedSpace.normalize y ∈ Metric.sphere (0 : E) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hy₀
  have hU' : (⟨_,hys⟩ : Metric.sphere (0 : E) 1) ∈ U := by rwa [← hpre]
  have hmem : NormedSpace.normalize y ∈ W :=
    Submodule.subset_span (mem_image_of_mem _ hU')
  change y ∈ W
  simpa only [NormedSpace.norm_smul_normalize] using W.smul_mem ‖y‖ hmem

/-- Choose the two model grids inside any prescribed regular angular
neighborhood, even if its diameter is arbitrarily small. -/
theorem exists_roundLink_basis_in_patch (U : Set RoundLink) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b : Module.Basis (Fin 4) ℝ (Euc 4), ∃ x : Fin 4 → RoundLink,
      (∀ i, (x i : Euc 4) = b i) ∧ ∀ i, x i ∈ U := by
  classical
  have hs := (span_unit_sphere_patch U hU hne).ge
  let b := Module.Basis.ofSpan hs
  let b₀ := Module.finBasisOfFinrankEq ℝ (Euc 4) (show Module.finrank ℝ (Euc 4) = 4 by simp)
  let e := b.indexEquiv b₀
  let b' := b.reindex e
  have he : range b' ⊆ Subtype.val '' U := by
    rw [show range b' = range b from b.range_reindex e]
    exact Module.Basis.ofSpan_subset hs
  have hx (i : Fin 4) := he (mem_range_self i)
  choose x hU hx' using hx
  exact ⟨b',x,hx',hU⟩

end BryantBlueprint.SphericalEnd
