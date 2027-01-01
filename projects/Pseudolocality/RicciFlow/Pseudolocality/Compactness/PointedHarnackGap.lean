/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedHarnackUniformConvergence
import RicciFlow.Pseudolocality.Compactness.PointedSliceConvergence
import RicciFlow.Pseudolocality.Rigidity.PointedCompactGap
import RicciFlow.Analysis.Entropy.SlicePerelmanSmooth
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
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal CompactlySupported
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

variable [NeZero (Module.finrank ℝ E)]

/-- The actual same smooth Harnack limit gives one fixed test and an eventual
negative gap on the actual original radius-sqrt-time balls. -/
theorem exists_original_harnack_ball_gap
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
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hcompleteSeq : ∀ i, RiemannianMetricComplete (g i (-t)))
    (hVnonpos : ∀ i x, slicePerelmanV (g i (-t)) (u i t) t x ≤ 0)
    (hneg : ∃ x ∈ riemannianBallOf (L.flow (-t)) L.space.basepoint (Real.sqrt t),
      slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x < 0) :
    ∃ χ : C^∞⟮I, L.space.M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : L.space.M → ℝ) ∧
      tsupport (χ : L.space.M → ℝ) ⊆
        riemannianBallOf (L.flow (-t)) L.space.basepoint (Real.sqrt t) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, χ x * slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x
        ∂riemannianVolumeMeasure I L.space.M (L.flow (-t))) = -2 * beta ∧
      ∀ᶠ n in atTop,
        let i := L.subseq (φ n)
        let e := L.maps.partialDiffeomorph (φ n)
        let q := e.target.indicator (fun y => χ (e.symm y))
        let B := riemannianBallOf (g i (-t)) (X.obj i).basepoint (Real.sqrt t)
        let μ := riemannianVolumeMeasure I (X.obj i).M (g i (-t))
        ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ B ∧
          (∀ x ∈ e.source, q (e x) = χ x) ∧
          (∀ y, q y ∈ Icc (0 : ℝ) 1) ∧
          IntegrableOn (slicePerelmanV (g i (-t)) (u i t) t) B μ ∧
          (∫ y in B, slicePerelmanV (g i (-t)) (u i t) t y ∂μ) ≤ -beta := by
  have ht' : -t ∈ Icc (-T) 0 := by constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC, _⟩ := L.exists_slice_metric_convergence ht' φ hφ
  have hV (i : ℕ) : Continuous (slicePerelmanV (g i (-t)) (u i t) t) :=
    (contMDiff_slicePerelmanV (g i (-t))
      ((hu i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨ht, mem_univ x⟩)) (hpos i t ht) ht.1).continuous
  have hVL : Continuous (slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t) :=
    (contMDiff_slicePerelmanV (L.flow (-t))
      (hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨ht, mem_univ x⟩)) (fun x => hvpos _ ⟨ht, mem_univ x⟩) ht.1).continuous
  have hc := L.original_harnack_density_tendstoLocallyUniformly_at_time
    hg u φ hφ v hu hpos hv hvpos hconv ht
  exact RicciFlow.Pseudolocality.Rigidity.exists_fixed_test_and_eventual_pointed_ball_gap
    (L.sliceMaps (-t) φ hφ) C hC (L.slice_complete (-t) ht').complete hcompleteSeq
    (fun i => slicePerelmanV (g i (-t)) (u i t) t)
    (slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t)
    hV hVL hVnonpos hc (Real.sqrt_pos.mpr ht.1) hneg

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
