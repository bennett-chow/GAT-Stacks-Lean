/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinates
import RicciFlow.Geometry.Manifold.OneFormLimit

/-! # Quantitative metric bounds for the actual limiting coframe

A fixed quadratic metric comparison passes to the same intrinsic coframe
limit. The comparison constant is preserved exactly; it does not depend on
an unspecified inverse norm of that limit.
-/

noncomputable section
open Bundle Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed two-sided metric bounds pass to the same chartwise limiting
coframe, including dimension zero. No compactness or connection is required. -/
theorem metric_comparison_of_chartwise_coframe_limit
    (gref : SmoothRiemannianMetric I M) (g : ℕ → SmoothRiemannianMetric I M)
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (omegaL : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ ι)
    (hcharts : ∀ p, TendstoLocallyUniformlyOn
      (fun n => oneFormInExtChart
        (fun x => (metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x
          ).toContinuousLinearMap) p)
      (oneFormInExtChart omegaL p) atTop (extChartAt I p).target)
    {Q : ℝ}
    (hlower : ∀ n x v, gref.inner x v v ≤ Q * (g n).inner x v v)
    (hupper : ∀ n x v, (g n).inner x v v ≤ Q * gref.inner x v v) :
    ∀ x v, gref.inner x v v ≤ Q * ‖omegaL x v‖ ^ 2 ∧
      ‖omegaL x v‖ ^ 2 ≤ Q * gref.inner x v v := by
  intro x v
  have hlim := tendsto_oneForm_of_chartwise_limit _ omegaL hcharts x
  have hc : Continuous (fun T : TangentSpace I x →L[ℝ] EuclideanSpace ℝ ι => T v) := by
    fun_prop
  have heval := hc.continuousAt.tendsto.comp hlim
  change Tendsto (fun n => metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x v)
    atTop (𝓝 (omegaL x v)) at heval
  have hsquare := heval.norm.pow 2
  have hnorm (n : ℕ) :
      ‖metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x v‖ ^ 2 =
        (g n).inner x v v := by
    rw [norm_metricFrameCoordinates, Real.sq_sqrt (metric_inner_self_nonneg _ _ _)]
  constructor
  · apply ge_of_tendsto (tendsto_const_nhds.mul hsquare)
    exact Filter.Eventually.of_forall (fun n => by simpa only [hnorm] using hlower n x v)
  · apply le_of_tendsto hsquare
    exact Filter.Eventually.of_forall (fun n => by simpa only [hnorm] using hupper n x v)

end DifferentialGeometry
