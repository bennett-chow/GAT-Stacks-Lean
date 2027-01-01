/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartLocalization
import RicciFlow.Analysis.Manifold.ChartPullback
import RicciFlow.Analysis.Manifold.CompactPartition
import RicciFlow.Analysis.Integration.Measure.Rademacher
import RicciFlow.Analysis.Sobolev.ModelMollification
import RicciFlow.Analysis.Sobolev.ChartEnergyLimit
import RicciFlow.Analysis.Sobolev.FiniteGradientSum
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Nonnegative compact-support Sobolev smoothing

Use one sequence from model mollification, pull it back through the same chart,
and control its actual metric-gradient error on a fixed compact set. The fixed
support allows passage from local to whole-manifold integrals.
-/

set_option autoImplicit false
noncomputable section
open Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.Analysis.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem gradientFun_zero_off_support (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) : gradientFun g f x = 0 := by
  have hf : f =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  apply gradientFun_eq_zero_of_mfderiv_eq_zero
  rw [hf.mfderiv_eq]
  simp only [mfderiv_const, ContinuousLinearMap.comp_zero]

/-- A nonnegative locally Lipschitz function compactly supported in one chart
has one smooth nonnegative approximation with common compact support, uniform
convergence and integrable actual metric-gradient errors tending to zero. -/
theorem exists_nonneg_smooth_compactSupport_uniform_gradient_approx_of_chart
    (g : SmoothRiemannianMetric I M) (α : M) {u : M → ℝ} {U : Set M}
    (hu : LocallyLipschitzOn (extChartAt I α).target (scalarOnE (I := I) α u))
    (hc : HasCompactSupport u) (hu0 : ∀ x, 0 ≤ u x) (hU : IsOpen U)
    (hs : tsupport u ⊆ U ∩ (chartAt H α).source) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∩ (chartAt H α).source ∧ tsupport u ⊆ K ∧
      ∃ v : ℕ → M → ℝ,
        (∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v j) ∧ tsupport (v j) ⊆ K ∧ ∀ x, 0 ≤ v j x) ∧
        TendstoUniformly v u atTop ∧
        (∀ j, Integrable (fun x => g.inner x
          (gradientFun g (v j) x - gradientFun g u x)
          (gradientFun g (v j) x - gradientFun g u x))
          (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
        Tendsto (fun j => ∫ x, g.inner x
          (gradientFun g (v j) x - gradientFun g u x)
          (gradientFun g (v j) x - gradientFun g u x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop (𝓝 0) := by
  let f := chartPullZero (I := I) α u
  have hsource : tsupport u ⊆ (chartAt H α).source := hs.trans inter_subset_right
  have hfc : HasCompactSupport f := hasCompactSupport_chartPullZero α hc hsource
  have hft : tsupport f ⊆ (extChartAt I α).target :=
    tsupport_chartPullZero_subset_target α hc hsource
  let Ω := (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U
  have hΩ : IsOpen Ω := (continuousOn_extChartAt_symm α).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) α) hU
  have hfΩ : tsupport f ⊆ Ω := by
    intro y hy
    refine ⟨hft hy, ?_⟩
    obtain ⟨x, hx, rfl⟩ := tsupport_chartPullZero_subset_image α hc hsource hy
    have hxs : x ∈ (extChartAt I α).source := by
      simpa only [extChartAt_source] using hsource hx
    simpa only [mem_preimage, (extChartAt I α).left_inv hxs] using (hs hx).1
  have hf0 : ∀ y, 0 ≤ f y := by
    intro y
    by_cases hy : y ∈ (extChartAt I α).target
    · simpa only [f, chartPullZero_mem α u hy, scalarOnE_def] using hu0 ((extChartAt I α).symm y)
    · simp only [f, chartPullZero_nmem α u hy, le_refl]
  obtain ⟨L, hL, hLΩ, hfL, C, hC, w, hw, hwlim, hwd⟩ :=
    Sobolev.exists_nonneg_smooth_compactSupport_uniform_derivative_approx_model
      (locallyLipschitz_chartPullZero α hc hsource hu) hfc hf0 hΩ hfΩ
  have hLt : L ⊆ (extChartAt I α).target := hLΩ.trans inter_subset_left
  let K := (extChartAt I α).symm '' L
  have hK : IsCompact K := hL.image_of_continuousOn
    ((continuousOn_extChartAt_symm α).mono hLt)
  have hKs : K ⊆ U ∩ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨(hLΩ hy).2, ?_⟩
    simpa only [extChartAt_source] using (extChartAt I α).map_target (hLt hy)
  have hreconstruct : chartPullback I α (f ∘ (toEuclidean (E := E)).symm) = u :=
    chartPullback_chartPullZero α hsource
  have huK : tsupport u ⊆ K := by
    rw [← hreconstruct]
    exact (tsupport_chartPullback_model_subset α hfc hft).trans (image_mono hfL)
  let v : ℕ → M → ℝ := fun j => chartPullback I α (w j ∘ (toEuclidean (E := E)).symm)
  have hvc (j : ℕ) : HasCompactSupport (w j) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hw j).2.1
  have hvt (j : ℕ) : tsupport (w j) ⊆ (extChartAt I α).target :=
    (hw j).2.1.trans hLt
  have hv (j : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v j) ∧
      tsupport (v j) ⊆ K ∧ ∀ x, 0 ≤ v j x := by
    refine ⟨contMDiff_chartPullback_model α (hw j).1 (hvc j) (hvt j),
      (tsupport_chartPullback_model_subset α (hvc j) (hvt j)).trans
        (image_mono (hw j).2.1), ?_⟩
    intro x
    by_cases hx : x ∈ (chartAt H α).source
    · simpa only [v, chartPullback_apply_of_mem α _ hx, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply] using (hw j).2.2.1 (extChartAt I α x)
    · simp only [v, chartPullback_apply_of_notMem α _ hx, le_refl]
  have hvlim : TendstoUniformly v u atTop := by
    have h := tendstoUniformly_chartPullback_model (I := I) α hwlim
    change TendstoUniformly v (chartPullback I α (f ∘ (toEuclidean (E := E)).symm)) atTop at h
    rwa [hreconstruct] at h
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have htransfer {P : E → Prop} (hP : ∀ᵐ y ∂modelHaar (E := E), P y) :
      ∀ᵐ x ∂μ.restrict K, P (extChartAt I α x) := by
    rw [show μ.restrict K = (chartLocalMeasure g α).restrict K from
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK
        (hKs.trans inter_subset_right)]
    apply ae_mono MeasureTheory.Measure.restrict_le_self
    apply Integration.Measure.ae_chartLocalMeasure_of_model_ae g α
    filter_upwards [hP] with y hy hyt
    simpa only [(extChartAt I α).right_inv hyt] using hy
  have hxt {x : M} (hx : x ∈ K) : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source (by simpa only [extChartAt_source] using (hKs hx).2)
  have hvd (j : ℕ) : ∀ᵐ x ∂μ.restrict K, MDifferentiableAt I 𝓘(ℝ, ℝ) (v j) x :=
    Filter.Eventually.of_forall fun x => (hv j).1.mdifferentiable (by simp) x
  have hud : ∀ᵐ x ∂μ.restrict K, MDifferentiableAt I 𝓘(ℝ, ℝ) u x := by
    filter_upwards [ae_restrict_mem hK.measurableSet, htransfer hC.ae_differentiableAt]
      with x hx hd
    rw [← hreconstruct]
    exact mdifferentiableAt_chartPullback_model α (hKs hx).2 hd
  have hB (j : ℕ) : ∀ᵐ x ∂μ.restrict K,
      ‖fderiv ℝ (scalarOnE (I := I) α (v j)) (extChartAt I α x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [show fderiv ℝ (scalarOnE (I := I) α (v j)) (extChartAt I α x) =
      fderiv ℝ (w j) (extChartAt I α x) from
        fderiv_scalarOnE_chartPullback_model α (w j) (hxt hx)]
    exact norm_fderiv_le_of_lipschitz ℝ (hw j).2.2.2
  have hlim : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun j => fderiv ℝ (scalarOnE (I := I) α (v j)) (extChartAt I α x))
        atTop (𝓝 (fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x))) := by
    filter_upwards [ae_restrict_mem hK.measurableSet, htransfer hwd] with x hx hd
    have he (j : ℕ) : fderiv ℝ (scalarOnE (I := I) α (v j)) (extChartAt I α x) =
        fderiv ℝ (w j) (extChartAt I α x) :=
      fderiv_scalarOnE_chartPullback_model α (w j) (hxt hx)
    have heu : fderiv ℝ (scalarOnE (I := I) α u) (extChartAt I α x) =
        fderiv ℝ f (extChartAt I α x) := by
      rw [← hreconstruct]
      exact fderiv_scalarOnE_chartPullback_model α f (hxt hx)
    simpa only [he, heu] using hd
  obtain ⟨hi, ht⟩ := Sobolev.integral_chart_weighted_gradient_error_tendsto_zero
    g α hK (hKs.trans inter_subset_right) (w := fun _ => (1 : ℝ))
    (integrableOn_const hK.measure_ne_top) hvd hud hB hlim
  simp only [one_mul] at hi ht
  have hzero (j : ℕ) (x : M) (hx : x ∉ K) : g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x) = 0 := by
    rw [gradientFun_zero_off_support g (fun h => hx ((hv j).2.1 h)),
      gradientFun_zero_off_support g (fun h => hx (huK h)), sub_self, map_zero]
  refine ⟨K, hK, hKs, huK, v, hv, hvlim,
    fun j => (hi j).integrable_of_forall_notMem_eq_zero (hzero j), ?_⟩
  exact ht.congr' (Filter.Eventually.of_forall fun j =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero j))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] [TopologicalSpace M] in
private theorem uniform_limit_finite_sum {ι : Type*} (s : Finset ι)
    {v : ι → ℕ → M → ℝ} {u : ι → M → ℝ}
    (hv : ∀ i ∈ s, TendstoUniformly (v i) (u i) atTop) :
    TendstoUniformly (fun j x => ∑ i ∈ s, v i j x) (fun x => ∑ i ∈ s, u i x) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      exact Filter.Eventually.of_forall fun _ _ => by
        simpa only [Finset.sum_empty, dist_self] using hε
  | insert i s hi ih =>
      have htail := ih (fun k hk => hv k (Finset.mem_insert_of_mem hk))
      have hadd := (hv i (Finset.mem_insert_self i s)).add htail
      rw [Metric.tendstoUniformly_iff] at hadd ⊢
      simpa only [Finset.sum_insert hi, Pi.add_apply] using hadd

/-- A nonnegative chartwise locally Lipschitz function with compact support in
an open set admits one nonnegative smooth sequence uniformly approaching it,
supported in one compact subset of that same open set, with integrable actual
metric-gradient errors tending to zero. No ambient compactness or completeness
is assumed. -/
theorem exists_nonneg_smooth_compactSupport_uniform_gradient_approx
    (g : SmoothRiemannianMetric I M) {η : M → ℝ} {U : Set M}
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (η ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport η) (hη0 : ∀ x, 0 ≤ η x) (hU : IsOpen U)
    (hs : tsupport η ⊆ U) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ tsupport η ⊆ K ∧
      ∃ v : ℕ → M → ℝ,
        (∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v j) ∧ tsupport (v j) ⊆ K ∧ ∀ x, 0 ≤ v j x) ∧
        TendstoUniformly v η atTop ∧
        (∀ j, Integrable (fun x => g.inner x
          (gradientFun g (v j) x - gradientFun g η x)
          (gradientFun g (v j) x - gradientFun g η x))
          (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
        Tendsto (fun j => ∫ x, g.inner x
          (gradientFun g (v j) x - gradientFun g η x)
          (gradientFun g (v j) x - gradientFun g η x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) atTop (𝓝 0) := by
  classical
  obtain ⟨S, χ, hχ⟩ :=
    SmoothPartitionOfUnity.exists_finite_compactSupport_subordinate_chartAt I hc hU hs
  let a : S → M → ℝ := fun i x => χ i x * η x
  have ha (i : S) := exists_nonneg_smooth_compactSupport_uniform_gradient_approx_of_chart
    g (i.val.val : M) (locallyLipschitzOn_scalarOnE_mul (i.val.val : M)
      (χ i).contMDiff (hη (i.val.val : M))) (hχ i).1.mul_right
      (fun x => mul_nonneg (χ.nonneg i x) (hη0 x)) hU
      (tsupport_mul_subset_left.trans (hχ i).2)
  choose L hL hLU haL w hw hwlim hwi hwenergy using ha
  have hsum : (fun x => ∑ i : S, a i x) = η := by
    funext x
    simp only [a, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport η
    · have hχsum : ∑ i : S, χ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
      rw [hχsum, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  let K := ⋃ i : S, L i
  have hK : IsCompact K := isCompact_iUnion hL
  have hKU : K ⊆ U := iUnion_subset fun i => (hLU i).trans inter_subset_left
  have haK (i : S) : tsupport (a i) ⊆ K :=
    (haL i).trans (subset_iUnion L i)
  have hηK : tsupport η ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    apply hx
    rw [← congrFun hsum x]
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport (fun h => hxK (haK i h))
  let v : ℕ → M → ℝ := fun j x => ∑ i : S, w i j x
  have hvsm (j : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v j) :=
    contMDiff_finsetSum (fun i _ => (hw i j).1)
  have hvK (j : ℕ) : tsupport (v j) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hxK (mem_iUnion.mpr ⟨i, (hw i j).2.1 h⟩))
  have hv0 (j : ℕ) (x : M) : 0 ≤ v j x :=
    Finset.sum_nonneg (fun i _ => (hw i j).2.2 x)
  have hvlim : TendstoUniformly v η atTop := by
    have h := uniform_limit_finite_sum Finset.univ (fun i _ => hwlim i)
    change TendstoUniformly v (fun x => ∑ i : S, a i x) atTop at h
    rwa [hsum] at h
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hηd : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) η x :=
    Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hη
  have had (i : S) : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) (a i) x := by
    filter_upwards [hηd] with x hx
    exact ((χ i).contMDiff.mdifferentiable (by simp) x).mul hx
  let q : ℕ → S → M → ℝ := fun j i x => w i j x - a i x
  have hqd (j : ℕ) (i : S) : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) (q j i) x := by
    filter_upwards [had i] with x hx
    exact ((hw i j).1.mdifferentiable (by simp) x).sub hx
  have hqe (j : ℕ) (i : S) :
      (fun x => g.inner x (gradientFun g (q j i) x) (gradientFun g (q j i) x)) =ᵐ[μ]
        (fun x => g.inner x (gradientFun g (w i j) x - gradientFun g (a i) x)
          (gradientFun g (w i j) x - gradientFun g (a i) x)) := by
    filter_upwards [had i] with x hx
    dsimp only [q]
    rw [gradientFun_sub g ((hw i j).1.mdifferentiable (by simp) x) hx]
  have hqi (j : ℕ) (i : S) : Integrable
      (fun x => g.inner x (gradientFun g (q j i) x) (gradientFun g (q j i) x)) μ :=
    (hwi i j).congr (hqe j i).symm
  have hql (i : S) : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (q j i) x) (gradientFun g (q j i) x) ∂μ) atTop (𝓝 0) :=
    (hwenergy i).congr' (Filter.Eventually.of_forall fun j => integral_congr_ae (hqe j i).symm)
  obtain ⟨hi, ht⟩ := Sobolev.integral_gradient_energy_finset_sum_tendsto_zero
    g Finset.univ (w := fun _ => (1 : ℝ)) aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (fun j i _ => hqd j i) (fun j i _ => by simpa only [one_mul] using hqi j i)
    (fun i _ => by simpa only [one_mul] using hql i)
  simp only [one_mul] at hi ht
  have hqs (j : ℕ) : (∑ i : S, q j i) = (fun x => v j x - η x) := by
    funext x
    simp only [Finset.sum_apply, q, Finset.sum_sub_distrib]
    rw [congrFun hsum x]
  have he (j : ℕ) :
      (fun x => g.inner x (gradientFun g (∑ i : S, q j i) x)
        (gradientFun g (∑ i : S, q j i) x)) =ᵐ[μ]
      (fun x => g.inner x (gradientFun g (v j) x - gradientFun g η x)
        (gradientFun g (v j) x - gradientFun g η x)) := by
    filter_upwards [hηd] with x hx
    rw [hqs, gradientFun_sub g ((hvsm j).mdifferentiable (by simp) x) hx]
  exact ⟨K, hK, hKU, hηK, v, fun j => ⟨hvsm j, hvK j, hv0 j⟩, hvlim,
    fun j => (hi j).congr (he j),
    ht.congr' (Filter.Eventually.of_forall fun j => integral_congr_ae (he j))⟩

end RicciFlow.Analysis.Manifold
