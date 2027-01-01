/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashCapBallTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalGaussian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalCap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashCoreIntegral

/-! # Small-time Gaussian test lower bounds for a single local adjoint row -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
namespace BryantBlueprint
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
universe u
variable {E W : Type*} {M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace W] {I : ModelWithCorners ℝ E W} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace W M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an arbitrary smooth chart, even an incomplete one, a local adjoint row
attaining its terminal point satisfies the Euclidean small-time liminf for
every bounded nonnegative continuous potential test. -/
theorem LocalAdjointRow.eventually_potential_test_gt
    {g : ℝ → SmoothRiemannianMetric I M} {a T : ℝ} (ha : a < T)
    (hg : LocallySmoothOn g (Icc a T)) {p : M} {v : ℝ → M → ℝ}
    (hv : LocalAdjointRow g a T p v) (ψ : BoundedPotentialTest)
    (hψ : ψ.threshold < ∫ z : E, ψ.test (‖z‖ ^ 2 / 4) ∂euclideanHeatProbability E) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ψ.threshold < ∫ y, v (T-τ) y *
      ψ.test (perelmanPotential (Module.finrank ℝ E) τ (v (T-τ)) y)
      ∂riemannianVolumeMeasure I M (g (T-τ)) := by
  classical
  let L := (stdOrthonormalBasis ℝ E).toBasis.equivFunL.symm
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv L
  let : J.Boundaryless := boundaryless_modelChange L
  obtain ⟨D⟩ : Nonempty (LocalMetricCap J g a T p) := exists_localMetricCap L g ha hg p
  let : MeasurableSpace D.N := borel D.N
  let : BorelSpace D.N := ⟨rfl⟩
  let P : D.target := D.core ⟨p,D.mem_source⟩
  let w := fun s => (Subtype.val : D.target → D.N).extend
    (fun z : D.target => v s (D.core.symm z).val) 0
  let n := Module.finrank ℝ E
  let f (τ : ℝ) (y : M) := v (T-τ) y * ψ.test (perelmanPotential n τ (v (T-τ)) y)
  let W' (τ : ℝ) (z : D.N) := w (T-τ) z * ψ.test (perelmanPotential n τ (w (T-τ)) z)
  have hmetric (r : ℝ) : Diffeomorph.pullbackMetricCross ((g r).restrictOpen D.source)
      D.core.symm = (D.metric r).restrictOpen D.target :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr (D.pullback r)
  have hp : (D.core.symm P).val = p := congrArg Subtype.val (D.core.symm_apply_apply _)
  have hvP : LocalAdjointRow g a T (D.core.symm P).val v := by
    rw [hp]
    exact hv
  have hlead := fun (R : ℝ) (hR : 0 < R) =>
    localAdjointRow_cap_gaussian D.metric g ha D.locallySmooth hg D.target D.source
      D.core.symm (fun r _ => hmetric r) P v hvP (R := R) hR
  have hdata (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (T-a)) :
      (Integrable (W' τ) (riemannianVolumeMeasure J D.N (D.metric (T-τ))) ∧
        ∀ z, 0 ≤ W' τ z) ∧ (∫ z, W' τ z ∂riemannianVolumeMeasure J D.N (D.metric (T-τ))) ≤
        ∫ y, f τ y ∂riemannianVolumeMeasure I M (g (T-τ)) := by
    have hr : T-τ ∈ Ico a T := ⟨by linarith [hτ.2],by linarith [hτ.1]⟩
    obtain ⟨hi,hn,_⟩ := hv.mass (T-τ) hr
    obtain ⟨C,hC⟩ := ψ.bounded
    have hm := hi.aemeasurable
    have hpot : AEMeasurable (perelmanPotential n τ (v (T-τ)))
        (riemannianVolumeMeasure I M (g (T-τ))) :=
      (Real.measurable_log.comp_aemeasurable (hm.div_const _)).neg
    have hfn (y) : 0 ≤ f τ y := mul_nonneg (hn y) (ψ.nonneg _)
    have hfi : Integrable (f τ) (riemannianVolumeMeasure I M (g (T-τ))) :=
      (hi.mul_const C).mono' (hm.mul (ψ.continuous.measurable.comp_aemeasurable hpot)
        |>.aestronglyMeasurable) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hfn y)]
          exact mul_le_mul_of_nonneg_left (hC _) (hn y))
    have hoff (z : D.N) (hz : z ∉ D.target) : w (T-τ) z = 0 :=
      Function.extend_apply' _ _ _ (fun ⟨y,hy⟩ => hz (hy ▸ y.property))
    have hon (z : D.target) : w (T-τ) z.val = v (T-τ) (D.core.symm z).val :=
      Subtype.val_injective.extend_apply _ _ z
    obtain ⟨hw,he⟩ := integrable_and_integral_of_isometric_core (D.metric _) (g _)
      D.target D.source D.core.symm (hmetric (T-τ)) (f τ) hfi (W' τ)
      (fun z hz => by simp only [W',hoff z hz,zero_mul])
      (fun z => by simp only [W',f,perelmanPotential,hon])
    refine ⟨⟨hw,fun z => mul_nonneg ?_ (ψ.nonneg _)⟩,he.le.trans
      (setIntegral_le_integral hfi (Eventually.of_forall hfn))⟩
    by_cases hz : z ∈ D.target
    · rw [hon ⟨z,hz⟩]
      exact hn _
    · rw [hoff z hz]
  have htest := eventually_cap_potential_test_gt ha D.locallySmooth P.val w hlead ψ hψ
    (fun τ hτ => (hdata τ hτ).1)
  rw [← nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr ha)] at htest ⊢
  filter_upwards [htest,self_mem_nhdsWithin] with τ ht hτ
  exact ht.trans_le (hdata τ hτ).2

end BryantBlueprint
