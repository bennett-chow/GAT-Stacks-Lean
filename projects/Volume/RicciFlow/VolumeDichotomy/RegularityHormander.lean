/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityHormanderDistribution

/-! # The shrinker interior regularity input reduces to Euclidean Weyl

The sole standard PDE premise is the smooth locally uniformly parabolic
Euclidean Weyl lemma, a special case of Hörmander, Acta Math.119 (1967),
Theorem 1.1 (p.149), operator form (1.6). Native distributional solutions
use the fixed reference volume from the existing consumer. The transport
of that volume and of every compact test is proved in the imported leaves.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The exact existing manifold interior regularity input follows from the
explicit standard Euclidean parabolic Weyl theorem. The weak scalar is
only locally integrable and distributionally caloric. Its continuity,
derivatives, energy bounds, and smooth representative are conclusions or
unneeded; they are not additional hypotheses. -/
theorem smoothParabolicInteriorRegularityStatement_of_euclidean_weyl
    (hWeyl : EuclideanSmoothParabolicWeylStatement (E := E))
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    SmoothParabolicInteriorRegularityStatement (M := M) ν := by
  intro q G J O hJ hO hG u hweak t ht x hx
  let e := extChartAt 𝓘(ℝ, E) x
  have hxe : x ∈ e.source := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
  have hy : e x ∈ e.target := e.map_source hxe
  have heq : e.symm (e x) = x := e.left_inv hxe
  have hec : ContinuousAt e.symm (e x) := (continuousOn_extChartAt_symm x).continuousAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hy)
  have hOe : e.symm ⁻¹' O ∈ 𝓝 (e x) := hec (by simpa only [heq] using hO.mem_nhds hx)
  have hnb : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) :=
    inter_mem ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hy) hOe
  obtain ⟨K,hKnh,hKsub,_hK⟩ := local_compact_nhds hnb
  let Ω := interior K
  have hΩ : IsOpen Ω := isOpen_interior
  have hxΩ : e x ∈ Ω := mem_interior_iff_mem_nhds.mpr hKnh
  have hΩs : Ω ⊆ e.target := fun y hy => (hKsub (interior_subset hy)).1
  have hΩO : MapsTo e.symm Ω O := fun y hy => (hKsub (interior_subset hy)).2
  have hcoord := hweak.regularityHormander_coordinate_equation hJ hG x hΩ hΩs hΩO
  exact regularityHormander_representative_of_coordinate_equation hWeyl ν G u hJ hG ht x
    hΩ hxΩ hΩs hΩO hcoord

end RicciFlow.VolumeDichotomy
