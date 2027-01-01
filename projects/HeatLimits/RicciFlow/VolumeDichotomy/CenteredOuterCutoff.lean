/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredChartBump
import RicciFlow.VolumeDichotomy.CompactMetricUpper

/-! # A uniform central cutoff derived from the actual outer smooth chart -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M]

omit [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] in
/-- One actual bump and two uniform geometric bounds are produced before
choosing the positive pole time. No cutoff barrier or distance bound is a
premise: the bump is constructed in the common smooth limit chart and both
bounds follow from the original outer metric convergence. -/
theorem CenteredSmoothFlowChart.exists_uniform_central_cutoff
    {G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {x : ℕ → M}
    {H r₀ R₀ : ℝ} (hH : 0 < H)
    (c : CenteredSmoothFlowChart G x (-H) H (by linarith) r₀ R₀) :
    ∃ ρ r : ℝ, 0 < r ∧ r < ρ ∧
      IsCompact (riemannianClosedBallOf c.domain.metric c.domain.basepoint ρ) ∧
      ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) c.domain.basepoint,
        tsupport χ ⊆ riemannianClosedBallOf c.domain.metric c.domain.basepoint r ∧
        ∃ C L : ℝ, 0 ≤ C ∧ 0 < L ∧ ∀ᶠ n in atTop,
          (∀ t ∈ Icc 0 (H/2), ∀ y,
            |laplacian (LeviCivita (localPullMetric (G (c.seq n) t) (c.chartMap n)
              (c.localDiffeo n))) (localPullMetric (G (c.seq n) t) (c.chartMap n)
                (c.localDiffeo n)) χ y| ≤ C) ∧
          (∀ t ∈ Icc 0 (H/2), ∀ y ∈ riemannianClosedBallOf c.domain.metric c.domain.basepoint ρ,
            ∀ v : TangentSpace 𝓘(ℝ, E) y,
              (localPullMetric (G (c.seq n) t) (c.chartMap n) (c.localDiffeo n)).inner y v v ≤
                L * c.domain.metric.inner y v v) := by
  obtain ⟨ρ,r,hr,hrρ,hcompact,χ,hsupp⟩ :=
    exists_central_metric_bump c.domain.metric c.domain.basepoint
  let P := fun n t => localPullMetric (G (c.seq n) t) (c.chartMap n) (c.localDiffeo n)
  let g := c.flow.base.metric
  have hreg : Icc 0 (H/2) ⊆ (RealTimeInterval.closed (-H) H (by linarith)).regular := by
    intro t ht
    change -H < t ∧ t < H
    constructor <;> linarith [ht.1,ht.2]
  have hcar : Icc 0 (H/2) ⊆ Icc (-H) H := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hg := c.solution.smoothMetric.metricCLMSection_contMDiffOn hreg
  have hconv (K : Set c.domain.M) (hK : IsCompact K) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 (H/2),
        metricDerivNormSupOn K m (P n t) (g t) c.domain.metric < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (c.convergence K hK m ε hε)
    exact ⟨N,fun n hn t ht => hN n hn t (hcar ht)⟩
  let v : ℝ → c.domain.M → ℝ := fun _ y => χ y
  have hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (univ ×ˢ univ) :=
    (χ.contMDiff.comp contMDiff_snd).contMDiffOn
  have hJd : UniqueDiffOn ℝ (Icc 0 (H/2)) := uniqueDiffOn_Icc (half_pos hH)
  obtain ⟨A,hA,hheat,_⟩ := exists_compact_model_weak_error_bound g isCompact_Icc hJd hg v
    isOpen_univ (subset_univ _) hv χ.hasCompactSupport
  have hmodel : ∀ t ∈ Icc 0 (H/2), ∀ y ∈ tsupport χ,
      |laplacian (LeviCivita (g t)) (g t) χ y| ≤ A := by
    intro t ht y hy
    simpa [v] using hheat t ht y hy
  have hop := eventually_compact_scalar_operator_error_le c.domain.metric P g isCompact_Icc hJd
    hconv hg v (hv.mono (Set.prod_mono (subset_univ _) Subset.rfl))
    χ.hasCompactSupport zero_lt_one
  obtain ⟨L,hL,hupper⟩ := exists_eventually_metric_upper_on_compact c.domain.metric g P
    (half_pos hH).le hcompact hg (fun ε hε => by
      obtain ⟨N,hN⟩ := hconv _ hcompact 0 ε hε
      exact eventually_atTop.mpr ⟨N,hN⟩)
  refine ⟨ρ,r,hr,hrρ,hcompact,χ,hsupp,A+1,L,by positivity,hL,?_⟩
  filter_upwards [hop,hupper] with n hn hu
  refine ⟨?_,hu⟩
  intro t ht y
  by_cases hy : y ∈ tsupport χ
  · have hd := (hn t ht y hy).1
    have hm := hmodel t ht y hy
    have hb := abs_add_le
      (laplacian (LeviCivita (P n t)) (P n t) χ y -
        laplacian (LeviCivita (g t)) (g t) χ y)
      (laplacian (LeviCivita (g t)) (g t) χ y)
    rw [sub_add_cancel] at hb
    exact hb.trans ((add_le_add hd hm).trans_eq (add_comm 1 A))
  · rw [(laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (P n t)) (P n t)
      (notMem_tsupport_iff_eventuallyEq.mp hy)).1,abs_zero]
    positivity

end RicciFlow.VolumeDichotomy
