/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedPositiveLimit
import RicciFlow.Pseudolocality.Kernel.DiagonalLowerBound
import RicciFlow.Analysis.Entropy.SlicePerelmanV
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

/-! # Original diagonal data supplies the common positive basepoint bound -/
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

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy

omit [I.Boundaryless] in
/-- Individual terminal conditions and the same original Harnack sign supply a
common lower bound at every positive time. The scalar bound may depend on the
desired time, but no uniform terminal convergence rate is used. -/
theorem pointed_density_diagonal_lower_bound
    (u : ∀ i, ℝ → (X.obj i).M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hPDE : ∀ i t, t ∈ Ioo 0 T → ∀ x, HasDerivAt (fun s => u i s x)
      (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
        metricScalarAt (g i (-t)) x * u i t x) t)
    (hpos : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 < u i t x)
    (hv : ∀ i t, t ∈ Ioo 0 T →
      slicePerelmanV (g i (-t)) (u i t) t (X.obj i).basepoint ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      perelmanPotential (Module.finrank ℝ E) t (u i t) (X.obj i).basepoint)
      (𝓝[>] 0) (𝓝 0))
    (C : ℝ → ℝ)
    (hR : ∀ i t, t ∈ Ioo 0 T → ∀ s ∈ Ioc 0 t,
      metricScalarAt (g i (-s)) (X.obj i).basepoint ≤ C t) :
    ∀ i t, t ∈ Ioo 0 T →
      perelmanDensityPrefactor (Module.finrank ℝ E) t * Real.exp (-C t * t / 3) ≤
        u i t (X.obj i).basepoint ∧
      0 < perelmanDensityPrefactor (Module.finrank ℝ E) t * Real.exp (-C t * t / 3) := by
  intro i t ht
  let Dr := RealTimeInterval.openClosed 0 t t ⟨ht.1, le_rfl⟩
  let G : MetricConnectionFamily (I := I) (M := (X.obj i).M) ℝ :=
    { metric := fun s => g i (-s), connection := fun s => LeviCivita (g i (-s)),
      metricCompatible := fun s => leviCivitaConnectionOfMetric_isMetricCompatible (g i (-s)) }
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hreg : Ioo 0 t ⊆ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hheat : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr G
      (fun s x => -metricScalarAt (g i (-s)) x) (u i) := by
    refine ⟨(hu i).mono (prod_mono hreg Subset.rfl),
      (hu i).continuousOn.mono (prod_mono hsub Subset.rfl), ?_, ?_⟩
    · intro s hs
      exact (hu i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨hsub hs, mem_univ x⟩)
    · intro s hs x
      change HasDerivAt (fun r => u i r x)
        (laplacian (LeviCivita (g i (-s))) (g i (-s)) (u i s) x +
          -metricScalarAt (g i (-s)) x * u i s x) s
      rw [neg_mul, ← sub_eq_add_neg]
      exact hPDE i s (hreg hs) x
  have hsign : ∀ s ∈ Ioo 0 t,
      perelmanV G (fun r x => metricScalarAt (g i (-r)) x) (u i) s (X.obj i).basepoint ≤ 0 := by
    intro s hs
    exact hv i s (hreg hs)
  have hh := RicciFlow.Pseudolocality.Kernel.perelman_diagonal_lower_bound rfl rfl
    G (fun s x => metricScalarAt (g i (-s)) x) (u i) hheat
    (fun s hs => hpos i s (hsub hs)) (X.obj i).basepoint hsign
    (fun s hs => hR i t ht s ⟨hs.1, hs.2.le⟩) (hzero i) t ⟨ht.1, le_rfl⟩
  exact hh.2

end RicciFlow.Pseudolocality.Compactness
