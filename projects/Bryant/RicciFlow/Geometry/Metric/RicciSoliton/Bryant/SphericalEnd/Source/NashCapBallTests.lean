/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashGaussianLaw
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashGaussianTests
import RicciFlow.Analysis.Heat.Evolving.CompactPrototypeAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTwoTests
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # Small-time potential tests for Borel heat densities on a closed cap

The row may have a jump across the boundary of the embedded chart. Global
integrability and nonnegativity of the tested row suffice; the asymptotic
calculation uses only its leading Gaussian at the pole.
-/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory Bamler
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.PDE.RicciFlow.Entropy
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

/-- A closed metric cap only needs an endpoint-smooth metric family on the
retained slab, a local Gaussian profile, and integrability of the tested row. -/
theorem eventually_cap_potential_test_gt [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {a T : ℝ} (ha : a < T)
    (hg : MetricFamilyLocallySmoothOn g a T) (p : M) (v : ℝ → M → ℝ)
    (hlead : ∀ R > (0 : ℝ), TendstoUniformlyOn (fun τ (z : TangentSpace I p) =>
      (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        v (T - τ) (expMap (g T) p (Real.sqrt τ • z)))
      (fun z => Real.exp (-(g T).inner p z z / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {z | (g T).inner p z z ≤ R ^ 2})
    (G : BoundedPotentialTest) (hG : G.threshold <
      ∫ z : E, G.test (‖z‖ ^ 2 / 4) ∂euclideanHeatProbability E)
    (hI : ∀ τ ∈ Ioc (0 : ℝ) (T - a),
      let F := fun y =>
        v (T - τ) y * G.test (perelmanPotential (Module.finrank ℝ E) τ (v (T - τ)) y)
      Integrable F (riemannianVolumeMeasure I M (g (T - τ))) ∧ ∀ y, 0 ≤ F y) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), G.threshold < ∫ y, v (T - τ) y *
      G.test (perelmanPotential (Module.finrank ℝ E) τ (v (T - τ)) y)
      ∂riemannianVolumeMeasure I M (g (T - τ)) := by
  obtain ⟨C,hC⟩ := G.bounded
  have hbound (s : ℝ) : |G.test s| ≤ C := by
    simpa only [abs_of_nonneg (G.nonneg s)] using hC s
  obtain ⟨A,hA,hqA⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((gaussian_closedBall_test_tendsto (E := E) G.test G.continuous hbound)
      |>.eventually_const_lt hG)).exists
  obtain ⟨δ,hδ,g',hs,heq⟩ := exists_contMDiffOn_metric_family_extension a T ha.le g hg
  let J := Ioo (a-δ) (T+δ)
  have hJ : IsOpen J := isOpen_Ioo
  have hT : T ∈ J := ⟨by linarith,by linarith⟩
  have hTg := heq T ⟨ha.le,le_rfl⟩
  have hg' : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g' J := by
    intro z hz
    exact ⟨J ×ˢ univ,(hJ.prod isOpen_univ).mem_nhds hz,fun q => (g' q.1).inner q.2,
      hs,fun _ _ _ => rfl⟩
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space (E := TangentSpace I)
  let Q : ChartedSpace.CompactPreferredChartCore I M :=
    { center := p
      carrier := {(extChartAt I p) p}
      isCompact := isCompact_singleton
      subset_target := singleton_subset_iff.mpr ((extChartAt I p).map_source
        (mem_extChartAt_source p)) }
  obtain ⟨N,hN⟩ := exists_normalChartTube_of_compact_core (stdOrthonormalBasis ℝ E) g'
    hJ (fun t _ => RiemannianMetricComplete.of_compact (g' t)) hs Q
    (a := T-δ/2) (c := T+δ/2) (by intro r hr; exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  have hp : (T,p) ∈ N.base := by
    apply hN
    refine ⟨⟨by linarith,by linarith⟩,⟨(extChartAt I p) p,rfl,?_⟩⟩
    exact (extChartAt I p).left_inv (mem_extChartAt_source p)
  let K : KernelFunction M := fun _ _ y s => v s y
  have hr (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (T - a)) : g' (T - τ) = g (T - τ) :=
    heq _ ⟨by linarith [hτ.2],by linarith [hτ.1]⟩
  have hloc := normalBall_potential_test_tendsto (K := K) N hp hJ hg' hT hA
    (by rw [hTg]; exact hlead A hA) G.test G.continuous C hbound
    (by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [hr τ hτ]
      exact (hI τ hτ).1.integrableOn)
  rw [← nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr ha)]
  filter_upwards [hloc.eventually_const_lt hqA,self_mem_nhdsWithin] with τ ht hτ
  rw [hr τ hτ] at ht
  exact ht.trans_le (setIntegral_le_integral (hI τ hτ).1 (Eventually.of_forall (hI τ hτ).2))

end BryantBlueprint
