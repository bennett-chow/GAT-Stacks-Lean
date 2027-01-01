/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundGoodTimes
import Mathlib.Topology.Bases

/-! # Countably many fixed regular-carrier grids refine all open neighborhoods -/
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- An eight-point carrier grid whose model images form the Cartesian
product of an angular basis and two distinct axial samples. -/
structure CarrierGrid {P : Type*} (F : P → RoundCylinder) where
  basis : Module.Basis (Fin 4) ℝ (Euc 4)
  angle : Fin 4 → RoundLink
  angle_basis : ∀ i, (angle i : Euc 4) = basis i
  height : Fin 2 → ℝ
  distinct : height 0 ≠ height 1
  mark : Fin 4 → Fin 2 → P
  image : ∀ i j, F (mark i j) = (angle i,height j)

/-- A whole exact grid fits in each nonempty open patch of an open
cylinder marking, however small or anisotropic that patch is. -/
theorem exists_carrierGrid_in_open {P : Type*} [TopologicalSpace P]
    (F : P → RoundCylinder) (hF : IsOpenMap F) {U : Set P} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ G : CarrierGrid F, ∀ i k, G.mark i k ∈ U := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨X,Z,hX,hx,hZ,hz,hi⟩ := mem_nhds_prod_iff'.mp
    ((hF U hU).mem_nhds (mem_image_of_mem F hp))
  obtain ⟨b,x,hbx,hx'⟩ := exists_roundLink_basis_in_patch X hX ⟨_,hx⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hZ.mem_nhds hz)
  let z : Fin 2 → ℝ := ![(F p).2,(F p).2+δ/2]
  have hzz : z 0 ≠ z 1 := by dsimp [z]; linarith
  have hz' (i : Fin 2) : z i ∈ Z := by
    fin_cases i
    · exact hz
    · apply hball
      change |(F p).2+δ/2 - (F p).2| < δ
      rw [show (F p).2+δ/2-(F p).2 = δ/2 by ring,abs_of_pos (by linarith : 0 < δ/2)]
      linarith
  have hm (i : Fin 4) (k : Fin 2) : ∃ q ∈ U, F q = (x i,z k) := hi ⟨hx' i,hz' k⟩
  choose w hwu hwe using hm
  exact ⟨⟨b,x,hbx,z,hzz,w,hwe⟩,hwu⟩

/-- Select countably many grids before choosing a differentiation time.
Every nonempty open carrier neighborhood still contains a whole selected grid. -/
theorem exists_countable_carrierGrids {P : Type*} [TopologicalSpace P] [SecondCountableTopology P]
    (F : P → RoundCylinder) (hF : IsOpenMap F) :
    ∃ G : Set (CarrierGrid F), G.Countable ∧ ∀ U : Set P, IsOpen U → U.Nonempty →
      ∃ g ∈ G, ∀ i k, g.mark i k ∈ U := by
  classical
  obtain ⟨B,hB,hne,hbasis⟩ := TopologicalSpace.exists_countable_basis P
  have hgrid (u : B) := exists_carrierGrid_in_open F hF (hbasis.isOpen u.2)
    (nonempty_iff_ne_empty.mpr fun h => hne (h ▸ u.2))
  choose g hg using hgrid
  let : Countable B := hB.to_subtype
  refine ⟨range g,countable_range _,fun U ho ⟨p,hp⟩ => ?_⟩
  obtain ⟨u,hu,_,hU⟩ := hbasis.mem_nhds_iff.mp (ho.mem_nhds hp)
  exact ⟨g ⟨u,hu⟩,mem_range_self _,fun i k => hU (hg ⟨u,hu⟩ i k)⟩

end BryantBlueprint.SphericalEnd
