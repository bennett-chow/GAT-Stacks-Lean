/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundCappedGrid
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedSampleGrid
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundMotion

/-! # Synchronizing all spatial pairs after choosing a good time -/
noncomputable section
open Set Filter MeasureTheory Asymptotics Topology DifferentialGeometry
open scoped Topology Asymptotics
namespace BryantBlueprint.SphericalEnd

/-- One full-measure set of times suffices for every pair of points of two
open markings. The witness pair for which the cap is inactive may be chosen
after the time. It supplies two small neighborhoods, and countably many
preselected exact rectangular grids refine all such neighborhoods. -/
theorem ae_all_pairs_of_capped_round_placements
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] (f : X → RoundCylinder) (g : Y → RoundCylinder)
    (hf : IsOpenMap f) (hg : IsOpenMap g) (A : ℝ → RoundMotion) (t : ℝ → Iio (0 : ℝ))
    (S : Set ℝ) (hS : MeasurableSet S) (B : ℝ) :
    let D := fun s x y => roundCylinderLength (t s) (f x) ((A s).map (g y))
    (∀ x y, ∃ C : ℝ, ∀ s ∈ S, ∀ T ∈ S, s ≤ T →
      min (D s x y) B ≤ min (D T x y) B+C*(T-s)) →
    ∀ᵐ T ∂volume.restrict S, DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T →
      Continuous (Function.uncurry (D T)) → (∃ x y, D T x y < B) →
      ∀ p q : RoundCylinder,
      (fun s => roundCylinderLength (t s) p ((A s).map q) -
        roundCylinderLength (t T) p ((A T).map q)) =O[𝓝[S] T] (fun s => s-T) := by
  classical
  intro D hD
  obtain ⟨G,hG,hGloc⟩ := exists_countable_carrierGrids f hf
  obtain ⟨K,hK,hKloc⟩ := exists_countable_carrierGrids g hg
  let : Countable G := hG.to_subtype
  let : Countable K := hK.to_subtype
  have hgrid (u : G) (v : K) :
      ∀ᵐ T ∂volume.restrict S, (∀ i j k l, D T (u.val.mark i k) (v.val.mark j l) < B) →
      DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T → ∀ p q : RoundCylinder,
      (fun s => roundCylinderLength (t s) p ((A s).map q) -
        roundCylinderLength (t T) p ((A T).map q)) =O[𝓝[S] T] (fun s => s-T) := by
    have h := roundGrid_ae_simultaneous_pair_displacement_of_capped u.val.basis v.val.basis
      u.val.angle v.val.angle u.val.angle_basis v.val.angle_basis u.val.height v.val.height
      u.val.distinct v.val.distinct
      (fun s => (A s).rotation.toContinuousLinearEquiv.toContinuousLinearMap)
      (fun s => (A s).angular) (fun _ _ => rfl) (fun s => (A s).sign) (fun s => (A s).shift)
      t S hS B (fun i j k l => by
        simpa only [D,u.val.image,v.val.image,RoundMotion.map] using
          hD (u.val.mark i k) (v.val.mark j l))
    filter_upwards [h] with T hT hsmall ht
    intro p q
    apply hT _ ht p.1 q.1 p.2 q.2
    simpa only [D,u.val.image,v.val.image,RoundMotion.map] using hsmall
  filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (hgrid u))] with T hT ht hcon hnear
  obtain ⟨x,y,hxy⟩ := hnear
  obtain ⟨U,V,hU,hx,hV,hy,hdist⟩ := mem_nhds_prod_iff'.mp
    ((isOpen_Iio.preimage hcon).mem_nhds (show (x,y) ∈ Function.uncurry (D T) ⁻¹' Iio B from hxy))
  obtain ⟨u,hu,hm⟩ := hGloc U hU ⟨x,hx⟩
  obtain ⟨v,hv,hn⟩ := hKloc V hV ⟨y,hy⟩
  exact hT ⟨u,hu⟩ ⟨v,hv⟩ (fun i j k l =>
    @hdist (u.mark i k,v.mark j l) ⟨hm i k,hn j l⟩) ht

end BryantBlueprint.SphericalEnd
