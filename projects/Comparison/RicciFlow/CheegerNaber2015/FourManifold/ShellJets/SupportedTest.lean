/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.SecondConvergence
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.TestForcing
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteSums

/-! Transplant one test with locally uniform second derivatives in all observing parameters. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Riemannian
open PoissonHessian Tensor0SBundle
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
variable {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

/-- Comparison jets through order two in all common original and model charts. -/
structure RegularChartFamily.HasSecondComparisonJets (C : RegularChartFamily J N M g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ∀ i, M i → V) (F : N → V) :
    Prop extends C.HasComparisonJets f F where
  second : ∀ k (L : Set E), IsCompact L → L ⊆ ball 0 (C.middle k) →
    TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i ∘ C.chart k i)))
      (fderiv ℝ (fderiv ℝ (F ∘ C.model k))) atTop L

variable [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, ConnectedSpace (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- A test supported in a single target disk gives globally smooth original functions,
including across the edge of its supporting harmonic disk. -/
theorem RegularChartFamily.exists_secondComparisonJets_of_supported [NeZero (Module.finrank ℝ E)]
    (C : RegularChartFamily J N M g)
    (hg : ∀ i, RiemannianMetricComplete (g i)) (j : J) {F : N → ℝ}
    (hF : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F) (hS : support F ⊆ C.model j '' ball 0 (C.inner j)) :
    ∃ f, C.HasSecondComparisonJets f F := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let K := closedBall (0 : E) (C.inner j)
  have hK : IsCompact K := isCompact_closedBall ..
  have ha := (C.inner_lt j).trans (C.middle_lt j)
  have hr : K ⊆ ball (0 : E) (C.radius j) := closedBall_subset_ball (ha.trans_le (C.outer_le j))
  obtain ⟨u, hu, hus, heq⟩ := exists_compact_parameter_test (C.model j) (C.source_eq j)
    (C.smooth j) ha hF hS
  obtain ⟨A, B, hA, hB, hD, hDD⟩ := exists_test_jet_bounds hu hK
  let f i := transplant (C.chart j i) (C.radius j) u
  have hsm i := ((C.harmonic j i).chart.transplant_smooth_compact hu hK hr hus).1
  have hjet i y := (C.harmonic j i).transplant_jet_bounds hu hK hr hus hA hB hD hDD y
  have hv k : TendstoUniformlyOn (fun i => f i ∘ C.chart k i) (F ∘ C.model k) atTop
      (closedBall 0 (C.middle k)) := by
    let L := closedBall (0 : E) (C.middle k)
    let P (z : K) := C.model j z.val
    let Q (z : L) := C.model k z.val
    have hp : Continuous P := continuousOn_iff_continuous_domRestrict.mp
      ((C.model j).continuousOn.mono (C.source_eq j ▸ closedBall_subset_ball ha))
    have hq : Continuous Q := continuousOn_iff_continuous_domRestrict.mp
      ((C.model k).continuousOn.mono (C.source_eq k ▸ closedBall_subset_ball (C.middle_lt k)))
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    apply Metric.tendstoUniformly_of_common_support_parameters (fun i (z : K) => C.chart j i z.val)
      (fun i (z : L) => C.chart k i z.val) P Q (fun z => u z.val) f F
    · intro i z
      exact (C.harmonic j i).chart.transplant_comp u (hr z.property)
    · intro z
      exact (heq (C.source_eq j ▸ closedBall_subset_ball ha z.property)).symm
    · intro i y hy
      obtain ⟨z, hz, rfl⟩ := (C.harmonic j i).chart.support_transplant_subset hus hy
      exact ⟨⟨z, hz.1⟩, rfl⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hS hy
      exact ⟨⟨z, ball_subset_closedBall hz⟩, rfl⟩
    · exact ((isCompact_range hp).union (isCompact_range hq)).uniformContinuousOn_of_continuous
        hF.continuous.continuousOn
    · exact div_nonneg hA (by norm_num : 0 ≤ (1/2 : ℝ))
    · intro i t z
      rw [dist_comm (C.chart k i t.val) (C.chart j i z.val)]
      change dist (f i (C.chart k i t.val)) (f i (C.chart j i z.val)) ≤ A / (1/2) *
        (riemannianEDistOf (g i) (C.chart j i z.val) (C.chart k i t.val)).toReal
      exact dist_sub_le_of_global_gradient (g i) (hg i) (hsm i) (div_nonneg hA (by norm_num))
          (fun y => (hjet i y).1) (C.chart j i z.val) (C.chart k i t.val)
    · intro ε hε
      filter_upwards [C.cross k j ε hε] with i hi
      exact fun t z => hi t.val t.property z.val (closedBall_subset_closedBall (C.inner_lt j).le
        z.property)
  have hmid k := (C.middle_lt k).le.trans (C.outer_le k)
  have hc k (L : Set E) (_ : IsCompact L) (hL : L ⊆ ball 0 (C.middle k)) :=
    (hv k).mono (hL.trans ball_subset_closedBall)
  have hH := (Real.sqrt_nonneg _).trans (hjet 0 (C.center j 0)).2
  have hfirst k := fderiv_convergence_in_moving_charts (hmid k) (C.harmonic k) hsm hH
    (fun i y => (hjet i y).1) (fun i y => (hjet i y).2) (hc k)
  refine ⟨f,⟨hsm,hv,hfirst⟩,fun k L hL hk => ?_⟩
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hval i (y : M i) : |f i y| ≤ V.toNNReal := by
    by_cases hy : y ∈ support (f i)
    · obtain ⟨z,hz,rfl⟩ := (C.harmonic j i).chart.support_transplant_subset hus hy
      change |(transplant (C.chart j i) (C.radius j) u ∘ C.chart j i) z| ≤ _
      rw [(C.harmonic j i).chart.transplant_comp u hz.2]
      exact (hV z hz.1).trans (Real.le_coe_toNNReal V)
    · rw [notMem_support.mp hy,abs_zero]
      exact V.toNNReal.coe_nonneg
  obtain ⟨P,D,hd⟩ := exists_transplant_laplacian_bounds (C.harmonic j) hK hr hu hus
  exact hessian_convergence_in_moving_charts (hmid k) (C.harmonic k) hsm hval
    (fun i y => (hjet i y).1.trans (Real.le_coe_toNNReal _))
    (fun i y => (hjet i y).2.trans (Real.le_coe_toNNReal _))
    (fun i y => (hd i y).1) (fun i y => (hd i y).2) (hc k) hL hk

end DifferentialGeometry.HarmonicRadius
