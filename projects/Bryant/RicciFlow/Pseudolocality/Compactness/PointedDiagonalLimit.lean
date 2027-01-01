/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedDiagonalBound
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

/-! # The positive pointed limit from original individual diagonal data -/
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

namespace ClosedPointedFlowLimit

/-- The unchanged original pointed pullbacks of nonnegative smooth backward
solutions with uniformly bounded mass have one globally smooth strictly positive limit,
with compact smooth convergence in every genuine smooth coordinate system. -/
theorem exists_positive_original_density_limit_of_diagonal_data
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (hdim : 0 < Module.finrank ℝ E)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hPDE : ∀ i t, t ∈ Ioo 0 T → ∀ x, HasDerivAt (fun s => u i s x)
      (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
        metricScalarAt (g i (-t)) x * u i t x) t)
    (hpos : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 < u i t x)
    (hmass : ∀ i t, t ∈ Ioo 0 T →
      ∫⁻ x, ENNReal.ofReal (u i t x)
        ∂riemannianVolumeMeasure I (X.obj i).M (g i (-t)) ≤ ENNReal.ofReal M₀)
    (hv : ∀ i t, t ∈ Ioo 0 T →
      slicePerelmanV (g i (-t)) (u i t) t (X.obj i).basepoint ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      perelmanPotential (Module.finrank ℝ E) t (u i t) (X.obj i).basepoint)
      (𝓝[>] 0) (𝓝 0))
    (C : ℝ → ℝ)
    (hR : ∀ i t, t ∈ Ioo 0 T → ∀ s ∈ Ioc 0 t,
      metricScalarAt (g i (-s)) (X.obj i).basepoint ≤ C t)
    (hcurv : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ R : ℝ,
      ∀ t ∈ Icc a b, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.space.M → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ) ∧
      (∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z) ∧
      TendstoLocallyUniformlyOn
        (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2))
        v atTop (Ioo 0 T ×ˢ univ) ∧
      (∀ K, K ⊆ Ioo 0 T ×ˢ univ → IsCompact K → TendstoUniformlyOn
        (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
        ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
          (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
          (fun z => v (c.symm z))) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        HasDerivAt (fun s => v (s, x))
          (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
            metricScalarAt (L.flow (-t)) x * v (t, x)) t) := by
  have hb := pointed_density_diagonal_lower_bound u hu hPDE hpos hv hzero C hR
  exact L.exists_positive_original_density_limit hg hdim u hM₀ hu hPDE
    (fun i t ht x => (hpos i t ht x).le) hmass
    (fun t => perelmanDensityPrefactor (Module.finrank ℝ E) t * Real.exp (-C t * t / 3))
    (fun t ht => (hb 0 t ht).2) (fun i t ht => (hb i t ht).1) hcurv

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
