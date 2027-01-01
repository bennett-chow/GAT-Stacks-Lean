/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedHarnackConvergence
import RicciFlow.Geometry.Manifold.UniformConvergenceFromCharts
import RicciFlow.Pseudolocality.Compactness.PointedModelGeometry
import RicciFlow.Analysis.Entropy.SlicePerelmanGeometricConvergence
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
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

/-! # Smooth convergence of the actual original pointed Harnack densities -/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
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

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Calculus.Compactness
open RicciFlow.Analysis.Entropy
open DifferentialGeometry.Tensor.Coordinates

namespace ClosedPointedFlowLimit

/-- The actual original Harnack densities converge locally uniformly on the
whole original limit manifold at every interior positive backward time. The
sequence and pointed maps are the same as in the smooth density limit. -/
theorem original_harnack_density_tendstoLocallyUniformly_at_time
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : ℝ × L.space.M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hpos : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 < u i t x)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hvpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (hconv : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
      ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
        (fun z => v (c.symm z)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    TendstoLocallyUniformly
      (fun n x => slicePerelmanV (g (L.subseq (φ n)) (-t))
        (u (L.subseq (φ n)) t) t (L.maps.map (φ n) x))
      (slicePerelmanV (L.flow (-t)) (fun x => v (t, x)) t) atTop := by
  let σ := (t + T) / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith [ht.1, ht.2]
  have hσT : σ < T := by dsimp [σ]; linarith [ht.2]
  have htσ : t < σ := by dsimp [σ]; linarith [ht.2]
  let κ := Σ k : ℕ, L.domain k
  let c := fun q : κ => openDomainEuclideanChart I (L.domain q.1) q.2
  let V := fun q : κ => (c q).target
  have hcover (x : L.space.M) (_hx : x ∈ (univ : Set L.space.M)) :
      ∃ q : κ, x ∈ (c q).source ∧ c q x ∈ V q := by
    obtain ⟨k, hk⟩ := L.covers x
    let p : L.domain k := ⟨x, hk⟩
    have hp : x ∈ (c ⟨k, p⟩).source :=
      (mem_openDomainEuclideanChart_source (I := I) (L.domain k) p p).mpr
        (mem_extChartAt_source p)
    exact ⟨⟨k, p⟩, hp, (c ⟨k, p⟩).map_source hp⟩
  have hc (q : κ) : TendstoLocallyUniformlyOn
      (fun n y => slicePerelmanV (g (L.subseq (φ n)) (-t))
        (u (L.subseq (φ n)) t) t (L.maps.map (φ n) ((c q).symm y)))
      (fun y => slicePerelmanV (L.flow (-t)) (fun x => v (t, x)) t ((c q).symm y))
      atTop (V q) := by
    have hh := L.original_harnack_density_convergence_in_domain_chart hg u φ hφ v
      hu hpos hv hvpos hconv q.1 q.2 hσ hσT
    have huconv := tendstoLocallyUniformlyOn_of_mapCInf
      (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) q.2)) hh
    let a := fun y : Ec (E := E) => (t, (toEuclidean (E := E)).symm y)
    have ha : MapsTo a (V q) (Ioo 0 σ ×ˢ (extChartAt I q.2).target) := by
      intro y hy
      refine ⟨⟨ht.1, htσ⟩, ?_⟩
      change (toEuclidean (E := E)).symm y ∈ (extChartAt I q.2).target
      simpa only [V, c, openDomainEuclideanChart_target, mem_preimage] using hy
    have hcont : Continuous a := continuous_const.prodMk
      (toEuclidean (E := E)).symm.continuous
    exact huconv.comp a ha hcont.continuousOn
  exact tendstoLocallyUniformlyOn_univ.mp
    (tendstoLocallyUniformlyOn_of_chart_cover univ c V (fun q => (c q).open_target)
      hcover _ _ hc)

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
