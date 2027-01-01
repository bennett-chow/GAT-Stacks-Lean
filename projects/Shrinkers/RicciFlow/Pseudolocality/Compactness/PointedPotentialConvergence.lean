/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedPositiveLimit
import RicciFlow.Pseudolocality.Kernel.PotentialConvergence
import RicciFlow.Geometry.Manifold.SpacetimeChartInverse
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # Smooth convergence of the actual original pointed potentials -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace ClosedPointedFlowLimit

/-- The same original smooth density convergence gives smooth convergence of
its actual normalized logarithmic potential on every original-domain chart.
The same further subsequence is used, and only its local finite prefix is removed. -/
theorem original_potential_convergence_in_domain_chart
    (L : ClosedPointedFlowLimit X g T hT)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : ℝ × L.space.M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hvpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (hconv : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
      ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
        (fun z => v (c.symm z)))
    (k : ℕ) (p : L.domain k) :
    MapCInfConvergenceOnCompacts
      (Ioo 0 T ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (fun n z => perelmanPotential (Module.finrank ℝ E) z.1
        (u (L.subseq (φ n)) z.1)
        (L.maps.map (φ n) ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val))
      (fun z => perelmanPotential (Module.finrank ℝ E) z.1
        (fun x => v (z.1, x))
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val) := by
  let c := openDomainSpacetimeChart I (L.domain k) p
  let U := Ioo 0 T ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
  have hU : IsOpen U := isOpen_Ioo.prod
    ((isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous)
  have hc := openDomainSpacetimeChart_symm_contMDiffOn (I := I) (L.domain k) p
  have hUt : U ⊆ c.target := by
    intro z hz
    change z.1 ∈ (OpenPartialHomeomorph.refl ℝ).target ∧
      z.2 ∈ (openDomainEuclideanChart I (L.domain k) p).target
    exact ⟨mem_univ _, by simpa only [openDomainEuclideanChart_target] using hz.2⟩
  have hmaps : MapsTo c.symm U (Ioo 0 T ×ˢ univ) := fun z hz => ⟨hz.1, mem_univ _⟩
  have hvchart : ContDiffOn ℝ ∞ (fun z => v (c.symm z)) U := by
    exact (hv.comp (hc.mono hUt) hmaps).contDiffOn
  have huc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞
      (fun z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n)
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val)) U := by
    filter_upwards [eventually_ge_atTop (L.tail k)] with n hn
    have hh := RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation
      (fun (t : ℝ) (x : L.domain k) => u (L.subseq (φ n)) t (L.maps.map (φ n) x.val))
      (Ioo 0 T) p (L.local_pullback_density_contMDiffOn u hu k (φ n)
        (hn.trans (hφ.id_le n)))
    exact hh
  have hucv : MapCInfConvergenceOnCompacts U
      (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n)
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val))
      (fun z => v (c.symm z)) := by
    intro K hK hKU
    exact hconv c hc K hK (fun z hz => ⟨hUt (hKU hz), hmaps (hKU hz)⟩)
  exact RicciFlow.Pseudolocality.Kernel.mapCInfConvergenceOnCompacts_perelmanPotential
    hU (Module.finrank ℝ E) Prod.fst contDiff_fst.contDiffOn (fun z hz => hz.1.1)
    _ _ hucv huc hvchart (fun z hz => hvpos _ (hmaps hz))

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
