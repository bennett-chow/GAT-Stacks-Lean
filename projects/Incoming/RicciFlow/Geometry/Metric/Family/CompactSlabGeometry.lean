/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CurvatureContinuity
import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Original metric and curvature bounds on compact regular slabs -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}

theorem exists_compact_metric_curvature_bounds (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (q : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ J, ∀ x ∈ K,
      (∀ v : TangentSpace I x,
        C⁻¹ * q.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ C * q.inner x v v) ∧
      (∀ v : TangentSpace I x,
        |ricciTensor (g t) x v v| ≤ C * (g t).inner x v v) ∧
      |metricScalarAt (g t) x| ≤ C := by
  have hm := metricTensor_cont_restrict_of_metricFamilySmoothOn g hg
    (fun t ht => D.regular_subset (hJD ht))
  have hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (univ : Set M)) :=
    fun _ hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hr := (DifferentialGeometry.PDE.RicciFlow.ricciCont_of_joint g D.regular
    D.regular_isOpen.uniqueDiffOn
    (chartGramMatrix_joint_contMDiffOn g D.regular hjoint)).mono hJD
  obtain ⟨R, hR, hbR⟩ := exists_tensor_quadratic_bound_on_compact g
    (fun t x => metricRicciAt (g t) x) hJ hK hm hr
  have hq := metricTensor_cont_restrict_of_metricFamilySmoothOn (fun _ => q)
    (metricFamilySmoothOn_stationary q (RealTimeInterval.univ 0))
    (fun _ (_ : _ ∈ J) => mem_univ _)
  obtain ⟨B, hB, hbB⟩ := exists_tensor_quadratic_bound_on_compact (fun _ => q)
    (fun t x => metricTensorField (g t) x) hJ hK hq hm
  obtain ⟨c, hc, hbc⟩ := hg.metric_lower_on_compact_time hJ
    (fun t ht => D.regular_subset (hJD ht)) hK q
  obtain ⟨S, hS⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (hg.metricScalar_continuousOn.mono (prod_mono hJD (subset_univ K)))
  let C := max 1 (max c⁻¹ (max B (max R S)))
  have hC : 1 ≤ C := le_max_left _ _
  have hcC : c⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hRC : R ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hSC : S ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCi : C⁻¹ ≤ c := by
    have hh := one_div_le_one_div_of_le (inv_pos.mpr hc) hcC
    simpa only [one_div, inv_inv] using hh
  refine ⟨C, hC, fun t ht x hx => ⟨?_, ?_, ?_⟩⟩
  · intro v
    constructor
    · exact (mul_le_mul_of_nonneg_right hCi
        (metric_inner_self_nonneg q x v)).trans (hbc t ht x hx v)
    · have hb := hbB t ht x hx v
      simp only [quad02, metricTensorField_apply] at hb
      exact ((le_abs_self _).trans hb).trans
        (mul_le_mul_of_nonneg_right hBC (metric_inner_self_nonneg q x v))
  · intro v
    have hb := hbR t ht x hx v
    have he : quad02 (metricRicciAt (g t) x) v = ricciTensor (g t) x v v := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      apply congrArg (metricRicciAt (g t) x)
      funext i
      fin_cases i <;> rfl
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hRC (metric_inner_self_nonneg (g t) x v))
  · have hh : |metricScalarAt (g t) x| ≤ S := by
      simpa only [Real.norm_eq_abs] using hS (t, x) ⟨ht, hx⟩
    exact hh.trans hSC

theorem exists_uniform_open_metric_curvature_bounds (hg : MetricFamilySmoothOn D g)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (q : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : TopologicalSpace.Opens M, (U : Set M) ⊆ K →
      ∀ t ∈ J, ∀ x : U,
        (∀ v : TangentSpace I x,
          C⁻¹ * (q.restrictOpen U).inner x v v ≤ ((g t).restrictOpen U).inner x v v ∧
            ((g t).restrictOpen U).inner x v v ≤ C * (q.restrictOpen U).inner x v v) ∧
        (∀ v : TangentSpace I x,
          |ricciTensor ((g t).restrictOpen U) x v v| ≤
            C * ((g t).restrictOpen U).inner x v v) ∧
        |metricScalarAt ((g t).restrictOpen U) x| ≤ C := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC, hb⟩ := hg.exists_compact_metric_curvature_bounds hJ hJD hK q
  refine ⟨C, hC, fun U hU t ht x => ⟨?_, ?_, ?_⟩⟩
  · intro v
    simpa only [SmoothRiemannianMetric.restrictOpen_inner] using
      (hb t ht x.val (hU x.property)).1 v
  · intro v
    simpa only [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner] using
      (hb t ht x.val (hU x.property)).2.1 v
  · simpa only [DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_restrictOpen]
      using (hb t ht x.val (hU x.property)).2.2

end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
