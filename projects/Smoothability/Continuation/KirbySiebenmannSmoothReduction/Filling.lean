import Continuation.KirbySiebenmannSmoothLinear.Atlas
import Continuation.KirbySiebenmannChoiceIndependence.Isomorphism

/-! The preferred smooth diagonal charts fill the open image of the entire tangent bundle. -/
noncomputable section
open Bundle Manifold Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Smoothability
open IndexTheory.Donaldson

theorem diagonalTangentChart_fills_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (p : M) :
    (diagonalTangentChart I p).FillsOverBase (diagonalNeighborhood I M) := by
  let d := tangentDiagonalNeighborhoodEquiv I M
  let e := trivializationAt E (TangentSpace I) p
  change d.chart.target ∩ d.chart.symm ⁻¹' e.source =
    (diagonalNeighborhood I M : Set (M × M)) ∩ Prod.fst ⁻¹' e.baseSet
  have htarget : d.chart.target = (diagonalNeighborhood I M : Set (M × M)) :=
    tangentDiagonalNeighborhoodEquiv_target I M
  ext z
  constructor
  · rintro ⟨hz, hv⟩
    have hproj : (d.chart.symm z).proj = z.1 := d.symm_map_projection z hz
    refine ⟨htarget ▸ hz, ?_⟩
    change z.1 ∈ e.baseSet
    rw [← hproj]
    exact e.mem_source.mp hv
  · rintro ⟨hz, hv⟩
    have hz' : z ∈ d.chart.target := htarget.symm ▸ hz
    have hproj : (d.chart.symm z).proj = z.1 := d.symm_map_projection z hz'
    refine ⟨hz', e.mem_source.mpr ?_⟩
    rw [hproj]
    exact hv

local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
  [IsManifold I₄ ∞ M]

theorem smooth_diagonal_neighborhood_is_full :
    IsDiagonalBundleNeighborhoodOn (diagonalNeighborhood I₄ M) ⊤ := by
  apply (isDiagonalBundleNeighborhoodOn_top_iff _).mpr
  intro x
  refine ⟨diagonalTangentChart I₄ x, ?_, diagonalTangentChart_fills_neighborhood I₄ x⟩
  exact mem_baseSet_trivializationAt Model4 (TangentSpace I₄) x

/-- Over a smooth manifold every full-fiber neighborhood of the actual diagonal is
isomorphic to the entire native tangent vector bundle. This compares the original
projection and zero section on the given atlas. -/
theorem exists_tangent_bundle_iso_diagonal_neighborhood (N : Opens (M × M))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) :
    ∃ H : TangentBundle I₄ M ≃ₜ N, (∀ v, (H v).val.1 = v.proj) ∧
      (∀ z, (H.symm z).proj = z.val.1) ∧
      ∀ y : M, (H (zeroSection Model4 (TangentSpace I₄) y)).val = (y, y) := by
  let D := diagonalNeighborhood I₄ M
  let G := diagonalNeighborhoodHomeomorph I₄ M
  obtain ⟨K, hp, _, hs⟩ := exists_diagonal_bundle_neighborhood_isomorphism D N
    smooth_diagonal_neighborhood_is_full hN
  let H := G.trans K
  have hb (v : TangentBundle I₄ M) : (H v).val.1 = v.proj :=
    (hp (G v)).trans (diagonalNeighborhoodHomeomorph_fst I₄ M v)
  refine ⟨H, hb, ?_, ?_⟩
  · intro z
    have h := (hb (H.symm z)).symm
    rwa [H.apply_symm_apply] at h
  · intro y
    have hz := diagonalNeighborhoodHomeomorph_zeroSection I₄ M y
    have hD : (y, y) ∈ D := hz ▸ (G (zeroSection Model4 (TangentSpace I₄) y)).property
    obtain ⟨c, hy, _, hc⟩ := hN.2 y trivial
    have hmem : (y, y) ∈ (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) :=
      (show c.chart.source = _ from hc) ▸ c.section_mem_source y hy
    have he : G (zeroSection Model4 (TangentSpace I₄) y) = ⟨(y, y), hD⟩ := Subtype.ext hz
    exact (congrArg (fun z : D => (K z).val) he).trans (congrArg Subtype.val (hs y hD hmem.1))

end Smoothability
