/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Kernel.SuppliedKernelLimit
import RicciFlow.Pseudolocality.Compactness.PointedDefectGap
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackSign
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackIdentity
import RicciFlow.Pseudolocality.Compactness.PointedModelScalarConvergence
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

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy

open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace ClosedPointedFlowLimit

/-- The same supplied kernels, original pointed flow limit and retained terminal
 defect yield one positive smooth limit and a fixed negative gap on the original
 balls. This consumes supplied kernels and does not construct a kernel producer. -/
theorem exists_positive_supplied_kernel_limit_and_ball_gap
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (hdim : 0 < Module.finrank ℝ E)
    [∀ i, CompactSpace (X.obj i).M]
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (hV : ∀ i t, t ∈ Ioo 0 T → ∀ x,
      slicePerelmanV (g i (-t)) (terminalDensity (K i) (X.obj i).basepoint 0 t) t x ≤ 0)
    (hzero : ∀ i, Tendsto (fun t => Real.sqrt t *
      terminalPotential (Module.finrank ℝ E) (K i) (X.obj i).basepoint 0 t
        (X.obj i).basepoint) (𝓝[>] 0) (𝓝 0))
    (C : ℝ → ℝ)
    (hR : ∀ i t, t ∈ Ioo 0 T → ∀ s ∈ Ioc 0 t,
      metricScalarAt (g i (-s)) (X.obj i).basepoint ≤ C t)
    {b R : ℝ} (hb : b ∈ Ioo 0 T)
    (hcurv : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ R)
    (hdefect : Real.sqrt (normSq0S (L.flow 0) L.space.basepoint 4
        (metricRm04At (L.flow 0) L.space.basepoint)) = 1 ∨
      ¬ ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow 0) :
    let u := fun i => terminalDensity (K i) (X.obj i).basepoint 0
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
            metricScalarAt (L.flow (-t)) x * v (t, x)) t) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x ≤ 0) ∧
    ∃ χ : C^∞⟮I, L.space.M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : L.space.M → ℝ) ∧
      tsupport (χ : L.space.M → ℝ) ⊆
        riemannianBallOf (L.flow (-b)) L.space.basepoint (Real.sqrt b) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, χ x * slicePerelmanV (L.flow (-b)) (fun y => v (b, y)) b x
        ∂riemannianVolumeMeasure I L.space.M (L.flow (-b))) = -2 * beta ∧
      ∀ᶠ n in atTop,
        let i := L.subseq (φ n)
        let e := L.maps.partialDiffeomorph (φ n)
        let q := e.target.indicator (fun y => χ (e.symm y))
        let B := riemannianBallOf (g i (-b)) (X.obj i).basepoint (Real.sqrt b)
        let μ := riemannianVolumeMeasure I (X.obj i).M (g i (-b))
        ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ B ∧
          (∀ x ∈ e.source, q (e x) = χ x) ∧
          (∀ y, q y ∈ Icc (0 : ℝ) 1) ∧
          IntegrableOn (slicePerelmanV (g i (-b)) (u i b) b) B μ ∧
          (∫ y in B, slicePerelmanV (g i (-b)) (u i b) b y ∂μ) ≤ -beta := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hdim⟩
  let u := fun i => terminalDensity (K i) (X.obj i).basepoint 0
  have hcurvInt : ∀ a c : ℝ, 0 < a → a < c → c < T → ∃ R : ℝ,
      ∀ t ∈ Icc a c, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R := by
    intro a c ha _hac hc
    exact ⟨R, fun t ht x => hcurv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x⟩
  obtain ⟨φ, v, hφ, hv, hvpos, hlu, hcu, hcharts, heq, _hf, _hfconv, _hVconv,
    _hVsmooth, hVLim, _hVeq⟩ :=
    L.exists_positive_supplied_kernel_limit hg hdim K hK hV hzero C hR hcurvInt
  have hu (i : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ) := by
    have hh := terminalDensity_contMDiffOn (hK i).smooth le_rfl (X.obj i).basepoint
    exact hh.mono (fun z hz => ⟨⟨hz.1.1, by simpa only [zero_sub, neg_neg] using hz.1.2.le⟩,
      mem_univ _⟩)
  have hp (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : (X.obj i).M) : 0 < u i t x :=
    terminalDensity_pos (hK i) le_rfl
      ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩ (X.obj i).basepoint x
  refine ⟨φ, v, hφ, hv, hvpos, hlu, hcu, hcharts, heq, hVLim, ?_⟩
  exact L.exists_original_harnack_ball_gap_of_terminal_defect hg u φ hφ v hu hp hv hvpos
    hcharts hb (fun i => RiemannianMetricComplete.of_compact (g i (-b)))
    (fun i x => hV i b hb x) heq hVLim hb.2 le_rfl hcurv hdefect

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
