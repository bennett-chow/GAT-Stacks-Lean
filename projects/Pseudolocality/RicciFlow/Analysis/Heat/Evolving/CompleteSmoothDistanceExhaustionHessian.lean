/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceHessianWindow
import RicciFlow.Geometry.Operator.HessianQuadraticNormBound
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Smooth proper distance exhaustion with gradient and Hessian control -/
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

/-- An interior reference slice of a complete bounded-curvature Ricci flow
admits one smooth proper distance exhaustion with uniform gradient and genuine
two-sided Hessian control. The distance comparison uses the terminal metric. -/
theorem exists_complete_smooth_distance_exhaustion_with_hessian_at_interior
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    {σ : ℝ} (haσ : a < σ) (hσb : σ < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    ∃ C G H₀ : ℝ, 1 ≤ C ∧ 0 < G ∧ 0 < H₀ ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, (g σ).inner x (gradientFun (g σ) ρ x) (gradientFun (g σ) ρ x) ≤ G) ∧
      (∀ x, ∀ v : TangentSpace I x, |hessFun (g σ) ρ x v v| ≤ H₀ * (g σ).inner x v v) ∧
      ∀ x, 1 + (riemannianEDistOf (g b) p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf (g b) p x).toReal := by
  classical
  have hab := haσ.trans hσb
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
  obtain ⟨G, hG, hgrad⟩ := canonical_complete_distance_heat_gradient_on_window p g K
    (δ := σ - a) (sub_pos.mpr haσ) (by linarith) hn hflow
    hcomplete hB hRm hsm.continuousOn hdata
  obtain ⟨J, hJ, hhess⟩ := canonical_complete_distance_heat_hessian_on_interior_window p g K
    (δ := σ - a) (sub_pos.mpr haσ) (by linarith) hn hflow
    hcomplete hB hRm hsm.continuousOn hdata
  let F := fun y => (riemannianEDistOf (g b) p y).toReal
  let u := compactDataEvolution g K a F σ
  let ρ := fun x => 1 + D + u x
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u :=
    hreg.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨haσ, hσb.le⟩, mem_univ _⟩)
  have hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ := contMDiff_const.add hu
  have hcmp (x : M) : 1 + F x ≤ ρ x ∧ ρ x ≤ 1 + 2 * D + F x := by
    have hh := havg a σ le_rfl haσ hσb.le x
    have hueq : u x = ∫ y, K x σ y a * F y ∂riemannianVolumeMeasure I M (g a) := by
      simp only [u, compactDataEvolution, ite_eq_right (ne_of_gt haσ)]
    have hlo := (abs_le.mp hh.2).1
    have hhi := (abs_le.mp hh.2).2
    dsimp only [ρ]
    rw [hueq]
    change -(D) ≤ (∫ y, K x σ y a * F y ∂riemannianVolumeMeasure I M (g a)) - F x at hlo
    change (∫ y, K x σ y a * F y ∂riemannianVolumeMeasure I M (g a)) - F x ≤ D at hhi
    constructor <;> linarith
  have hρgrad (x : M) :
      (g σ).inner x (gradientFun (g σ) ρ x) (gradientFun (g σ) ρ x) ≤ G := by
    have hg : gradientFun (g σ) ρ x = gradientFun (g σ) u x := by
      dsimp only [ρ]
      rw [gradientFun_add (g σ) mdifferentiableAt_const (hu.mdifferentiable (by simp) x),
        gradientFun_const, zero_add]
    rw [hg]
    exact hgrad σ ⟨by linarith, hσb.le⟩ x
  have hρhess (x : M) (v : TangentSpace I x) :
      |hessFun (g σ) ρ x v v| ≤ Real.sqrt J * (g σ).inner x v v := by
    have he : hessFun (g σ) ρ x v v = hessFun (g σ) u x v v := by
      exact congrArg (fun A => A v v)
        (DifferentialGeometry.Geometry.Connection.hessFun_add_const (g σ) (1 + D)
          isOpen_univ hu.contMDiffOn (mem_univ x))
    rw [he]
    exact (RicciFlow.Geometry.Operator.abs_hessian_le_sqrt_hessian_square (g σ) hu x v).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hhess σ ⟨by linarith, hσb⟩ x))
        (metric_inner_self_nonneg (g σ) x v))
  refine ⟨1 + 2 * D, G, Real.sqrt J, by linarith, hG, Real.sqrt_pos.mpr hJ,
    ρ, hρ, ?_, hρgrad, hρhess, hcmp⟩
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

end RicciFlow.Analysis.Heat.Evolving
