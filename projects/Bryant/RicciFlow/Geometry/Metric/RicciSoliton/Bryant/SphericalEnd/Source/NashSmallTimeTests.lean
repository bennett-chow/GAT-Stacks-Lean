/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashGaussianLaw
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashGaussianTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashCanonicalGaussian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTwoTests
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # The Gaussian lower bound for bounded physical potential tests at small time

On the complete smooth steady source the original heat law agrees with the
canonical volume-controlled kernel. A single sufficiently large rescaled normal
ball already detects any strict lower bound of a nonnegative Gaussian test. -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory Bamler
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
namespace BryantBlueprint
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E W M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace W] {I : ModelWithCorners ℝ E W} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace W M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded nonnegative continuous test at a smooth pole has small-time liminf
at least its Euclidean heat value. Volume control and the local leading Gaussian
suffice, including for a complete noncompact family. -/
theorem eventually_potential_test_gt_of_leading_gaussian
    {g : ℝ → SmoothRiemannianMetric I M}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g univ)
    (hc : ∀ t, RiemannianMetricComplete (g t))
    {a T b : ℝ} (ha : a < T) (hb : T ≤ b) {K : KernelFunction M}
    (hK : VolumeControlledKernel g a b K) (p : M)
    (hlead : ∀ R > (0 : ℝ), TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E) K p T τ
        (expMap (g T) p (Real.sqrt τ • v))) (fun v => Real.exp (-(g T).inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R^2})
    (G : BoundedPotentialTest) (hG : G.threshold <
        ∫ v : E, G.test (‖v‖ ^ 2 / 4) ∂euclideanHeatProbability E) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), G.threshold <
      ∫ y, terminalDensity K p T τ y * G.test (terminalPotential (Module.finrank ℝ E) K p T τ y)
        ∂riemannianVolumeMeasure I M (g (T - τ)) := by
  obtain ⟨C,hC⟩ := G.bounded
  have hbound (v : ℝ) : |G.test v| ≤ C := by
    simpa only [abs_of_nonneg (G.nonneg v)] using hC v
  obtain ⟨A,hA,hqA⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((gaussian_closedBall_test_tendsto (E := E) G.test G.continuous hbound)
      |>.eventually_const_lt hG)).exists
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space (E := TangentSpace I)
  let Q : ChartedSpace.CompactPreferredChartCore I M :=
    { center := p
      carrier := {(extChartAt I p) p}
      isCompact := isCompact_singleton
      subset_target := singleton_subset_iff.mpr ((extChartAt I p).map_source
        (mem_extChartAt_source p)) }
  obtain ⟨N,hN⟩ := exists_normalChartTube_of_compact_core (stdOrthonormalBasis ℝ E) g
    isOpen_univ (fun t _ => hc t) hg.contMDiffOn Q (a := T-1) (c := T+1) (subset_univ _)
  have hp : (T,p) ∈ N.base := by
    apply hN
    refine ⟨⟨by linarith,by linarith⟩,⟨(extChartAt I p) p,rfl,?_⟩⟩
    exact (extChartAt I p).left_inv (mem_extChartAt_source p)
  let ν (τ : ℝ) := riemannianVolumeMeasure I M (g (T-τ))
  let k (τ : ℝ) := terminalDensity K p T τ
  let F (τ : ℝ) (y : M) := k τ y * G.test (terminalPotential (Module.finrank ℝ E) K p T τ y)
  have hI (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (T-a)) : Integrable (F τ) (ν τ) ∧ ∀ y, 0 ≤ F τ y := by
    obtain ⟨h₁,h₂⟩ := hτ
    have hr : T-τ < T := by linarith
    have har : a ≤ T-τ := by linarith
    have hm := (hK.earlierMass _ T har hr hb p).1
    have hkn (y : M) : 0 ≤ k τ y := hK.nonneg ((T,p),(T-τ,y)) ⟨har,hr,hb⟩
    have hk : Continuous (k τ) := by
      apply continuousOn_univ.mp
      exact hK.smooth.continuousOn.comp
        ((continuousOn_const.prodMk continuousOn_const).prodMk
          (continuousOn_const.prodMk continuousOn_id)) (fun _ _ => ⟨har,hr,hb⟩)
    have hpot : Measurable (terminalPotential (Module.finrank ℝ E) K p T τ) := by
      unfold terminalPotential perelmanPotential
      exact (Real.measurable_log.comp (hk.measurable.div_const _)).neg
    have hn (y : M) : 0 ≤ F τ y := mul_nonneg (hkn y) (G.nonneg _)
    refine ⟨(hm.mul_const C).mono' (hk.measurable.mul
      (G.continuous.measurable.comp hpot)).aestronglyMeasurable ?_,hn⟩
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hn y)]
    exact mul_le_mul_of_nonneg_left (hC _) (hkn y)
  have hloc := normalBall_potential_test_tendsto N hp isOpen_univ hg (mem_univ T) hA
    (hlead A hA) G.test G.continuous C hbound
    (by filter_upwards [self_mem_nhdsWithin] with τ hτ; exact (hI τ hτ).1.integrableOn)
  rw [← nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr ha)]
  filter_upwards [hloc.eventually_const_lt hqA,self_mem_nhdsWithin] with τ ht hτ
  exact ht.trans_le (setIntegral_le_integral (hI τ hτ).1 (Eventually.of_forall (hI τ hτ).2))

end BryantBlueprint
