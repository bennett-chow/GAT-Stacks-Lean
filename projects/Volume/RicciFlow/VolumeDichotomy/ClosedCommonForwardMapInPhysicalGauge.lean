/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardCoordinateInverseOnFixedNeighborhood
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothRetractionOnFiniteCores

/-! # Reading the global forward embedding in one of its physical cores -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- In an interior core the common forward embedding agrees with the physical chart
composed with a coordinate change converging smoothly to the identity. The identity
is tested against the given forward maps and original rows, including on overlaps. -/
theorem HasPhysicalRetractionGauge.common_forward_map_in_coordinates
    {d n : ℕ} {M V N X : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    (e : V → X) (emb : Injective e) (b : M → V) (π : ℕ → N → V) (a : ℕ → M → N)
    {p : M} (gauge : HasPhysicalRetractionGauge (d := d) (n := n) e (e ∘ b) π a p)
    (K : Set M) (hp : p ∈ interior K) (W : Opens V) (Φ : ℕ → W → N)
    (agree : ∀ᶠ i in atTop, ∀ y ∈ K, ∀ w : W, π i (a i y) = w → Φ i w = a i y) :
    let c := extChartAtPartialDiffeomorph (𝓡 d) ∞ p
    ∃ (D : PartialDiffeomorph (𝓡 n) (𝓡 d) V (EuclideanSpace ℝ (Fin d)) ∞)
      (U : Set (EuclideanSpace ℝ (Fin d))) (o : ℕ) (η : ℕ → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)), IsOpen U ∧ c p ∈ U ∧ U ⊆ D.target ∧ U ⊆ c.target ∧
      (∀ z ∈ U, D.symm z = b (c.symm z)) ∧
      MapCInfConvergenceOnCompacts U η id ∧ ∀ᶠ i in atTop,
        ContDiffOn ℝ ∞ (η i) U ∧ MapsTo (η i) U c.target ∧
        ∀ z ∈ U, ∀ w : W, D.symm z = w → Φ (i+o) w = a (i+o) (c.symm (η i z)) := by
  intro c
  obtain ⟨D,B,o,op,center,target,toD,read,land,smooth,jets⟩ := gauge
  let Z := B ∩ c.symm ⁻¹' interior K
  have oZ : IsOpen Z := (c.contMDiffOn_invFun.continuousOn.mono target).isOpen_inter_preimage
    op isOpen_interior
  have cp : c p ∈ Z := ⟨center,
    (congrArg (· ∈ interior K) (c.left_inv (mem_extChartAt_source p))).mpr hp⟩
  let β (i : ℕ) z := D (π (i+o) (a (i+o) (c.symm z)))
  have restricted : MapCInfConvergenceOnCompacts Z β id :=
    fun H hH inc => jets H hH (inc.trans inter_subset_left)
  obtain ⟨U,V₀,uOpen,_,up,uZ,_,_,vZ,η,late,lim⟩ :=
    closedForward_coordinate_inverses_on_fixed_neighborhood oZ β
      (fun i => (smooth i).mono inter_subset_left) restricted cp
  have uB : U ⊆ B := uZ.trans inter_subset_left
  have vIn : V₀ ⊆ Z := subset_closure.trans vZ
  refine ⟨D,U,o,η,uOpen,up,uB.trans toD,uB.trans target,fun z hz => emb (read z (uB hz)),lim,?_⟩
  filter_upwards [late,(tendsto_add_atTop_nat o).eventually agree] with i inv same
  refine ⟨inv.1,fun z hz => target (vIn (inv.2.1 hz)).1,?_⟩
  intro z hz w hw
  have hz' := vIn (inv.2.1 hz)
  have into := land i (η i z) hz'.1
  have fixed : D (π (i+o) (a (i+o) (c.symm (η i z)))) = z := inv.2.2.1 z hz
  have lift := (D.left_inv into).symm.trans (congrArg D.symm fixed)
  exact same _ (interior_subset hz'.2) w (lift.trans hw)

end RicciFlow.VolumeDichotomy
