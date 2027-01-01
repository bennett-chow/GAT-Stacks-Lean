/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeLieLimitConstruction
import RicciFlow.Geometry.Connection.GaugeWeakStructureLimit

/-! # The geometric limiting Lie bracket and its same nondegenerate weak coframe

Actual geometric residuals construct the bracket, its Lie identities and
convergence rate. The same limiting bracket governs the actual continuous,
everywhere invertible coframe, with all-chart weak equations and the original
metric lower bound. The geometric corrector producer and integration remain
separate dependencies.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]

/-- Summable actual geometric corrections and residuals construct a genuine
limiting Lie bracket and its nondegenerate weak coframe with quantitative
mean convergence and a uniform lower bound in the original metric. -/
theorem exists_lie_coframe_limit_of_summable_residual
    (g : ℕ → SmoothRiemannianMetric I M)
    (D : ℕ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (hD : ∀ n i x, D n (X n i) x = 0)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (hX : ∀ n i x, X (n + 1) i x = (φ n x).symm (X n i x))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v)) (hsum : Summable δ)
    (t : ℕ → ℝ) (ht : Summable t)
    (hres : ∀ n x, ContinuousLinearMap.orderedBilinearNorm
      ((g (n + 1)).inner x) (fun i => X (n + 1) i x)
      ((D (n + 1)).torsion x -
        (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
          (frameTorsionForm (g n) (X n))).gaugeBilinear (φ n) (hφ n) x) ≤ t n)
    (b : M)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hfluct : ∀ n x, ContinuousLinearMap.orderedBilinearNorm
      ((g n).inner x) (fun i => X n i x)
      ((D n).torsion x - frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) x) ≤ ε n) :
    let Bn := fun n => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
      (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) b)
    ∃ B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      Tendsto Bn atTop (𝓝 B) ∧ (∀ n, ‖Bn n - B‖ ≤ ∑' k, t (n + k)) ∧
      (∀ a c, B a c = -B c a) ∧
      (∀ a c d, B (B a c) d + B (B c d) a + B (B d a) c = 0) ∧
    ∃ omegaL : ∀ x : M, TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ ι,
    ∃ C > 0,
      (∀ p : M,
        let omega := oneFormInExtChart (fun x => (omegaL x).toContinuousLinearMap) p
        ContinuousOn omega (extChartAt I p).target ∧
        TendstoLocallyUniformlyOn
          (fun n => oneFormInExtChart
            (fun x => (metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x
              ).toContinuousLinearMap) p) omega atTop (extChartAt I p).target ∧
        ∀ u v, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ (extChartAt I p).target →
          (∫ y, (fderiv ℝ f y u) • omega y v - (fderiv ℝ f y v) • omega y u ∂μ) =
            ∫ y, f y • B (omega y u) (omega y v) ∂μ) ∧
      ∀ x v, Real.sqrt ((g 0).inner x v v) ≤ C * ‖omegaL x v‖ := by
  intro Bn
  obtain ⟨B, hB, htail, hskew, hjac⟩ := exists_torsion_mean_lie_limit_of_summable_residual
    g D X hframe horth hD φ hφ hg hX δ hδ0 hδ hsmall hsum t ht hres b ε hε hfluct
  obtain ⟨omegaL, C, hC, hcharts, hlower⟩ := exists_weak_structure_coframe_of_summable_gauges
    g D X hframe horth hD φ hφ hg hX δ hδ0 hδ hsmall hsum b B hB ε hε hfluct (μ := μ)
  exact ⟨B, hB, htail, hskew, hjac, omegaL, C, hC, hcharts, hlower⟩

end DifferentialGeometry
