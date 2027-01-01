/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeCoframeLimit
import RicciFlow.Geometry.Connection.FrameCoordinatesChart
import RicciFlow.Geometry.Manifold.OneFormCoordinateLimit

/-! # The actual nondegenerate chartwise limit of geometric gauges

The limiting coframe is constructed as a continuous linear equivalence at
every point. Its actual chart coefficients are continuous and are the locally
uniform limits of the original smooth metric coframes. The lower bound uses
the original metric and a strictly positive constant, including dimension zero.
-/

noncomputable section
open Bundle Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summable actual geometric corrections construct a continuous, everywhere
invertible coframe with actual locally uniform chart convergence and a uniform
lower bound in the initial metric. -/
theorem exists_continuous_coframe_of_summable_gauges
    (g : ℕ → SmoothRiemannianMetric I M)
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (hX : ∀ n i x, X (n + 1) i x = (φ n x).symm (X n i x))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v)) (hsum : Summable δ) :
    ∃ omega : ∀ x : M, TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ ι,
    ∃ C > 0,
      (∀ p : M,
        ContinuousOn (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
          (extChartAt I p).target ∧
        TendstoLocallyUniformlyOn
          (fun n => oneFormInExtChart
            (fun x => (metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x
              ).toContinuousLinearMap) p)
          (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
          atTop (extChartAt I p).target) ∧
      ∀ x v, Real.sqrt ((g 0).inner x v v) ≤ C * ‖omega x v‖ := by
  let q := fun n => metricFrameCoordinates (g n) (X n) (hframe n) (horth n)
  obtain ⟨z, hz, _, _, hlower⟩ := exists_unit_limit_of_gauge_coframes
    g X hframe horth φ hφ hg hX δ hδ0 hδ hsmall hsum
  let omega (x : M) := (q 0 x).trans
    (ContinuousLinearEquiv.ofUnit (ContinuousMap.unitsLift.symm z x))
  have he (x : M) : (omega x).toContinuousLinearMap =
      ((z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x).comp
        (q 0 x).toContinuousLinearMap := rfl
  let B := (↑z⁻¹ : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
  refine ⟨omega, 1 + ‖B‖, by positivity, ?_, ?_⟩
  · intro p
    have hh := locallyUniform_chart_limit_of_relative q
      (z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) hz p
      (contDiffOn_metricFrameCoordinates_in_chart (g 0) (X 0) (hframe 0) (horth 0) p
        ).continuousOn
    simpa only [he] using hh
  · intro x v
    change Real.sqrt ((g 0).inner x v v) ≤ (1 + ‖B‖) *
      ‖(z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x (q 0 x v)‖
    exact (hlower x v).trans
      (mul_le_mul_of_nonneg_right (by linarith : ‖B‖ ≤ 1 + ‖B‖) (norm_nonneg _))

end DifferentialGeometry
