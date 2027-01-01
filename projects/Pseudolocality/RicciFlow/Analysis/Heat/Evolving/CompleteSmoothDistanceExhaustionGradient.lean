/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceGradient
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Smooth proper distance exhaustion with uniform gradient -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- Complete bounded-curvature Ricci flow supplies an actual smooth proper
function at its final reference metric, with additive distance comparison and
a uniform intrinsic gradient bound. A two-sided Hessian bound is still absent. -/
theorem exists_complete_smooth_distance_exhaustion_with_gradient
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    ∃ C G : ℝ, 1 ≤ C ∧ 0 < G ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, (g b).inner x (gradientFun (g b) ρ x) (gradientFun (g b) ρ x) ≤ G) ∧
      ∀ x, 1 + (riemannianEDistOf (g b) p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf (g b) p x).toReal := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K,
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading, hdiag,
    hgauss⟩ := exists_canonical_complete_kernel_with_rough_gaussian p g hab hn
      hflow hcomplete hB hRm
  obtain ⟨D, hD, havg⟩ := canonical_complete_distance_average p g K hab hn hflow
    hcomplete hB hRm hsm.continuousOn hdata
  have hreg := (canonical_complete_distance_heat_regularity p g K hab hn hflow
    hcomplete hB hRm hsm.continuousOn hdata le_rfl).1
  obtain ⟨G, hG, hgrad⟩ := canonical_complete_distance_heat_gradient p g K hab hn hflow
    hcomplete hB hRm hsm.continuousOn hdata
  let F := fun y => (riemannianEDistOf (g b) p y).toReal
  let u := compactDataEvolution g K a F b
  let ρ := fun x => 1 + D + u x
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u :=
    hreg.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨hab, le_rfl⟩, mem_univ _⟩)
  have hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ := contMDiff_const.add hu
  have hcmp (x : M) : 1 + F x ≤ ρ x ∧ ρ x ≤ 1 + 2 * D + F x := by
    have hh := havg a b le_rfl hab le_rfl x
    have hueq : u x = ∫ y, K x b y a * F y ∂riemannianVolumeMeasure I M (g a) := by
      simp only [u, compactDataEvolution, ite_eq_right (ne_of_gt hab)]
    have hlo := (abs_le.mp hh.2).1
    have hhi := (abs_le.mp hh.2).2
    dsimp only [ρ]
    rw [hueq]
    change -(D) ≤ (∫ y, K x b y a * F y ∂riemannianVolumeMeasure I M (g a)) - F x at hlo
    change (∫ y, K x b y a * F y ∂riemannianVolumeMeasure I M (g a)) - F x ≤ D at hhi
    constructor <;> linarith
  have hρgrad (x : M) :
      (g b).inner x (gradientFun (g b) ρ x) (gradientFun (g b) ρ x) ≤ G := by
    have hg : gradientFun (g b) ρ x = gradientFun (g b) u x := by
      dsimp only [ρ]
      rw [gradientFun_add (g b) mdifferentiableAt_const (hu.mdifferentiable (by simp) x),
        gradientFun_const, zero_add]
    rw [hg]
    exact hgrad x
  refine ⟨1 + 2 * D, G, by linarith, hG, ρ, hρ, ?_, hρgrad, hcmp⟩
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hρ.continuous, ?_⟩
  intro Q hQ
  obtain ⟨A, hA⟩ := hQ.bddAbove
  refine ((hcomplete b ⟨hab.le, le_rfl⟩).closedEBall_isCompact p (max 0 A)).of_isClosed_subset
    (hQ.isClosed.preimage hρ.continuous) ?_
  intro x hx
  change riemannianEDistOf (g b) p x ≤ ENNReal.ofReal (max 0 A)
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g b) p x)]
  apply ENNReal.ofReal_le_ofReal
  have hxA : ρ x ≤ A := hA hx
  have hh := (hcmp x).1
  change 1 + (riemannianEDistOf (g b) p x).toReal ≤ ρ x at hh
  linarith [le_max_right (0 : ℝ) A]

/-- The same smooth proper exhaustion has a single uniform gradient bound
for every original flow slice, by actual metric comparison. -/
theorem exists_complete_smooth_distance_exhaustion_with_uniform_gradient
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    ∃ C G : ℝ, 1 ≤ C ∧ 0 < G ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ t ∈ Icc a b, ∀ x,
        (g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x) ≤ G) ∧
      ∀ x, 1 + (riemannianEDistOf (g b) p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf (g b) p x).toReal := by
  obtain ⟨C, G, hC, hG, ρ, hρ, hproper, hgrad, hcmp⟩ :=
    exists_complete_smooth_distance_exhaustion_with_gradient p g hab hn hflow hcomplete hB hRm
  have hRm' : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (g t) x ≤ B := by
    simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] using hRm
  obtain ⟨_, Λ, hΛ, hlower, _⟩ := hamilton_reference_geometry g hab (by omega) hB
    hflow (hcomplete b ⟨hab.le, le_rfl⟩) hRm'
  refine ⟨C, Λ * G, hC, mul_pos (zero_lt_one.trans_le hΛ) hG,
    ρ, hρ, hproper, ?_, hcmp⟩
  intro t ht x
  exact (inner_gradFun_le_of_metric_lower_bound (g b) (g t) ρ x Λ
    (hlower t ht x)).trans (mul_le_mul_of_nonneg_left (hgrad x) (zero_le_one.trans hΛ))

end RicciFlow.Analysis.Heat.Evolving
