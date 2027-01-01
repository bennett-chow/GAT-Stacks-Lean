import IndexTheory.Analysis.RadialHeatKernelInitialPairing
import IndexTheory.Analysis.TwoFormHeatShiftedInitialLimit

/-! # The cut-off radial Gaussian column and its time-shifted initial value

Fix a centre `p`, an order `N` and an input two-covector `a` at `p`. In the
orthonormal exponential chart at `p` the cut-off Gaussian column is
`P s y = χ(y)² · heatKernel s (-(chart y)) · Σ_{j ≤ N} s^j • U_j a y`, where
`U_j` are the radial heat coefficients and `χ` is a smooth cut-off equal to one
at `p` with support in a small neighbourhood of `p`.

This file shows that `P s` is a global smooth two-form for every time `s`, that
its fibrewise L¹ norm is bounded for small positive times, that its pairing with
the fixed positive-time kernel row `K(t, x, ·)` converges to `K(t, x, p) a`, and
therefore that the heat flow of `P ε` at the moving time `t - ε` converges at
every point `x` to the actual heat-kernel column `K(t, x, p) a` as `ε → 0⁺`.

The inverse of the orthonormal exponential chart is only known to be smooth on
the normal ball of radius `expMapC2Radius`, so the neighbourhood supplied by the
static pairing theorem is intersected with that ball and with a common domain of
smoothness of the coefficients `U_0, …, U_N`.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis

private theorem column_fiberNorm_eq_norm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ u, Real.sqrt (D.inner u u) = ‖e u‖ := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  refine ⟨e, fun u => ?_⟩
  rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem column_fiberNorm_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (c : ℝ) (v : V) :
    Real.sqrt (D.inner (c • v) (c • v)) = |c| * Real.sqrt (D.inner v v) := by
  obtain ⟨e, he⟩ := column_fiberNorm_eq_norm D
  rw [he, he, map_smul, norm_smul, Real.norm_eq_abs]

private theorem column_fiberNorm_sum_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*} (s : Finset ι)
    (v : ι → V) :
    Real.sqrt (D.inner (∑ j ∈ s, v j) (∑ j ∈ s, v j)) ≤
      ∑ j ∈ s, Real.sqrt (D.inner (v j) (v j)) := by
  obtain ⟨e, he⟩ := column_fiberNorm_eq_norm D
  rw [he, map_sum]
  simp_rw [he]
  exact norm_sum_le _ _

section FibreNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem column_fiber_inner (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem column_continuous_fiberNorm (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [column_fiber_inner]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] in
private theorem column_integrable_fiberNorm (α : DifferentialForm I M 2) :
    Integrable (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (column_continuous_fiberNorm g α).continuousOn.integrableOn_compact
    isCompact_univ

omit [I.Boundaryless] [T2Space M] in
/-- A polynomial in the time `s ∈ [0, 1]` with smooth form coefficients has a
fibre norm bounded uniformly in the time and in the point; a scalar factor
comes out with its absolute value. -/
private theorem column_pointwise_bound (N : ℕ) (α : ℕ → DifferentialForm I M 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (c : ℝ) (y : M),
      Real.sqrt ((twoFormMetricData g y).inner
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤ B * |c| := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ y,
      Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (column_continuous_fiberNorm g (α j)).continuousOn
    exact ⟨C, fun y => (le_abs_self _).trans (hC y (mem_univ y))⟩
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (N + 1), |C j|,
    Finset.sum_nonneg (fun j _ => abs_nonneg _), fun s hs0 hs1 c y => ?_⟩
  have hsum : Real.sqrt ((twoFormMetricData g y).inner
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤
      ∑ j ∈ Finset.range (N + 1), |C j| := by
    refine (column_fiberNorm_sum_le (twoFormMetricData g y) (Finset.range (N + 1))
      (fun j => s ^ j • α j y)).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hj := column_fiberNorm_smul (twoFormMetricData g y) (s ^ j) (α j y)
    rw [abs_of_nonneg (pow_nonneg hs0 j)] at hj
    calc
      _ = s ^ j * Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) := hj
      _ ≤ 1 * |C j| := mul_le_mul (pow_le_one₀ hs0 hs1)
        ((hC j y).trans (le_abs_self _)) (Real.sqrt_nonneg _) zero_le_one
      _ = |C j| := one_mul _
  calc
    _ = |c| * Real.sqrt ((twoFormMetricData g y).inner
        (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) :=
      column_fiberNorm_smul (twoFormMetricData g y) c _
    _ ≤ |c| * ∑ j ∈ Finset.range (N + 1), |C j| :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg c)
    _ = (∑ j ∈ Finset.range (N + 1), |C j|) * |c| := mul_comm _ _

end FibreNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem column_finite_radial_smooth_domain (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ j ≤ N,
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction N with
  | zero =>
    obtain ⟨U,hU,hpU,_,hs⟩ := radialHeatCoefficientSection_contMDiffOn g p 0
    exact ⟨U,hU,hpU,fun j hj a => by simpa only [Nat.le_zero.mp hj] using hs a⟩
  | succ N ih =>
    obtain ⟨U,hU,hpU,hs⟩ := ih
    obtain ⟨V,hV,hpV,_,ht⟩ := radialHeatCoefficientSection_contMDiffOn g p (N+1)
    refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun j hj a => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (ht a).mono inter_subset_right
    · exact (hs j (Nat.le_of_lt_succ hj) a).mono inter_subset_left

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
private theorem column_smooth_radial_cutoff (g : SmoothRiemannianMetric I M)
    (p : M) {U : Set M} (hU : IsOpen U) (j : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hs : tsupport χ ⊆ U) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y,χ y • radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contMDiffAt.smul_section (hS.contMDiffAt (hU.mem_nhds (hs hy)))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z,0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
      (contMDiff_zeroSection ℝ
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)).contMDiffAt
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz,zero_smul]

omit [CompactSpace M] [T2Space (TangentBundle I M)] in
/-- The cut-off radial coefficients are global smooth two-forms. -/
private theorem column_exists_cutoff_forms (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) {V : Set M} (hV : IsOpen V)
    (hVcoef : ∀ j ≤ N, ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) V)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ V)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ α : ℕ → DifferentialForm I M 2, ∀ j ≤ N, ∀ y,
      α j y = χ y • radialHeatCoefficientSection g p j a y := by
  refine ⟨fun j => if hj : j ≤ N then
    ⟨fun y => χ y • radialHeatCoefficientSection g p j a y,
      column_smooth_radial_cutoff g p hV j a (hVcoef j hj a) χ hχ hs⟩ else 0,
    fun j hj y => ?_⟩
  simp only [dite_eq_left hj]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem column_contDiff_heatKernel (s : ℝ) :
    ContDiff ℝ ∞ (fun z : E =>
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s (-z)) := by
  unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
  exact contDiff_const.mul (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      ((contDiff_const_smul _).comp contDiff_neg)))))

omit [CompactSpace M] [T2Space M] in
/-- The inverse of the orthonormal exponential chart is smooth on a small open
neighbourhood of its centre. -/
private theorem column_framed_symm_smooth (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => (framedExpDiffeo g p).symm y) V := by
  let V := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)
  have hV : IsOpen V :=
    (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) (expMapC2Radius g p)
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self (expMapC2Radius_pos g p)
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt g p) V := by
    apply (normal_chart_at_cont_mdiff_on_infty g p).mono
    intro q hq
    refine ⟨normalChartAt g p q, hq.2, ?_⟩
    exact (normalChartAt_symm_apply g p ((normalChartAt g p).map_source hq.1)).symm.trans
      ((normalChartAt g p).left_inv hq.1)
  let L : E ≃L[ℝ] E :=
    (normalFrame g p).trans (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  exact ⟨V, hV, hpV, L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hchart⟩

omit [CompactSpace M] [T2Space M] in
/-- The cut-off Gaussian in the orthonormal exponential chart is a global smooth
function once the cut-off is supported where the chart inverse is smooth. -/
private theorem column_smooth_cutoff_gaussian (g : SmoothRiemannianMetric I M) (p : M)
    {V : Set M} (hV : IsOpen V)
    (hΨ : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => (framedExpDiffeo g p).symm y) V)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ V) (s : ℝ) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => χ y *
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · have h1 := hΨ.contMDiffAt (hV.mem_nhds (hs hy))
    have h2 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y =>
        DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
          (-((framedExpDiffeo g p).symm y))) y :=
      (column_contDiff_heatKernel (E := E) s).contMDiff.contMDiffAt.comp y h1
    exact hχ.contMDiffAt.mul h2
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0 : ℝ)) y := contMDiffAt_const
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz, zero_mul]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]
  [I.Boundaryless] in
/-- A smooth time-dependent scalar factor times a polynomial in time with smooth
form coefficients is a family of smooth forms. -/
private theorem column_exists_form (N : ℕ) (α : ℕ → DifferentialForm I M 2)
    (G : ℝ → M → ℝ) (hG : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G s)) :
    ∃ P : ℝ → DifferentialForm I M 2, ∀ s y,
      P s y = G s y • ∑ j ∈ Finset.range (N+1), s^j • α j y := by
  refine ⟨fun s => ⟨fun y => G s y • ∑ j ∈ Finset.range (N+1), s^j • α j y, ?_⟩,
    fun s y => rfl⟩
  exact (hG s).smul_section (ContMDiff.sum_section
    (fun j _ => (α j).contMDiff.const_smul_section (a := s^j)))

/-- The total mass of the cut-off Gaussian is eventually at most two. -/
private theorem column_eventually_gaussian_mass_le (g : SmoothRiemannianMetric I M)
    (p : M) (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hs : tsupport χ ⊆ (framedExpDiffeo g p).target) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ y, |χ y *
        DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
          (-((framedExpDiffeo g p).symm y))|
      ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ 2 := by
  have hsupp : tsupport (fun y => |χ y|) ⊆ (framedExpDiffeo g p).target := by
    have he : Function.support (fun y => |χ y|) = Function.support χ := by
      ext y
      simp only [Function.mem_support, ne_eq, abs_eq_zero]
    rw [tsupport, he]
    exact hs
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial g p 0
    (fun y => |χ y|) (fun _ _ => (1 : ℝ)) hχ.abs (HasCompactSupport.of_compactSpace _)
    (by rw [hχp, abs_one]) hsupp (fun _ _ => continuous_const)
  filter_upwards [hlim.eventually (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    self_mem_nhdsWithin] with s hs2 hs0
  refine le_trans (le_of_eq ?_) hs2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, smul_eq_mul,
      mul_one]
    rw [abs_mul, abs_of_nonneg
      (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel_nonneg hs0 _)]

/-- The cut-off radial Gaussian column is a family of global smooth two-forms,
given by the explicit formula at every time. Its fibrewise L¹ norm is bounded
for small positive times, and its pairing with a fixed positive-time row of the
heat kernel converges to the actual heat-kernel column at the centre. -/
theorem exists_radial_gaussian_column_weak_limit_and_integral_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (framedExpDiffeo g p).target ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ χ → χ p = 1 → tsupport χ ⊆ U →
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ, ∃ P : ℝ → DifferentialForm I M 2,
        (∀ (s : ℝ) (y : M), P s y =
          (χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
            (-((framedExpDiffeo g p).symm y))) •
            ∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y) ∧
        (∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) ∧
        ∀ (t : ℝ) (ht : 0 < t) (x : M),
          Tendsto (fun ε => ∫ y, twoFormHeatKernel g o t ht x y (P ε y)
            ∂riemannianVolumeMeasure (I := I) (M := M) g)
            (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p a)) := by
  obtain ⟨UA, hUA, hpUA, hUAt, hA⟩ :=
    exists_tendsto_integral_twoFormHeatKernel_radial_gaussian g o p N
  obtain ⟨V, hV, hpV, hVcoef⟩ := column_finite_radial_smooth_domain g p N
  obtain ⟨W, hW, hpW, hΨ⟩ := column_framed_symm_smooth g p
  refine ⟨UA ∩ (V ∩ W), hUA.inter (hV.inter hW), ⟨hpUA, hpV, hpW⟩,
    inter_subset_left.trans hUAt, fun χ hχ hχp hs a => ?_⟩
  have hsA : tsupport χ ⊆ UA := hs.trans inter_subset_left
  have hsV : tsupport χ ⊆ V := hs.trans (inter_subset_right.trans inter_subset_left)
  have hsW : tsupport χ ⊆ W := hs.trans (inter_subset_right.trans inter_subset_right)
  obtain ⟨α, hα⟩ := column_exists_cutoff_forms g p N hV hVcoef χ hχ hsV a
  let G : ℝ → M → ℝ := fun s y => χ y *
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
      (-((framedExpDiffeo g p).symm y))
  have hG : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G s) := fun s =>
    column_smooth_cutoff_gaussian g p hW hΨ χ hχ hsW s
  obtain ⟨P, hP⟩ := column_exists_form N α G hG
  have hform (s : ℝ) (y : M) : P s y =
      (χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))) •
        ∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y := by
    rw [hP s y]
    simp only [G, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hα j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) y]
    simp only [smul_smul]
    congr 1
    ring
  refine ⟨P, hform, ?_, fun t ht x => ?_⟩
  · obtain ⟨B, hB0, hB⟩ := column_pointwise_bound g N α
    refine ⟨B * 2, ?_⟩
    filter_upwards [column_eventually_gaussian_mass_le g p χ hχ.continuous hχp
      (hsA.trans hUAt), Ioc_mem_nhdsGT zero_lt_one] with s hmass hs01
    have hGint : Integrable (fun y => |G s y|)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
      simpa using (hG s).continuous.abs.continuousOn.integrableOn_compact isCompact_univ
    have hpt (y : M) : Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y)) ≤
        B * |G s y| := by
      have h := hB s hs01.1.le hs01.2 (G s y) y
      rw [← hP s y] at h
      exact h
    calc
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
          ∫ y, B * |G s y| ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_mono (column_integrable_fiberNorm g (P s)) (hGint.const_mul B) hpt
      _ = B * ∫ y, |G s y| ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_const_mul _ _
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hmass hB0
  · exact (hA χ hχ hχp hsA t ht x a).congr fun s => integral_congr_ae
      (Filter.Eventually.of_forall fun y =>
        congrArg (twoFormHeatKernel g o t ht x y) (hform s y).symm)

/-- The cut-off radial Gaussian column is a family of global smooth two-forms,
and its heat flow at the moving time `t - ε` converges at every point to the
actual heat-kernel column at the centre. -/
theorem exists_radial_gaussian_column_shifted_initial_limit
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (framedExpDiffeo g p).target ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ χ → χ p = 1 → tsupport χ ⊆ U →
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ, ∃ P : ℝ → DifferentialForm I M 2,
        (∀ s : ℝ, 0 < s → ∀ y : M, P s y =
          (χ y ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
            (-((framedExpDiffeo g p).symm y))) •
            ∑ j ∈ Finset.range (N+1), s^j • radialHeatCoefficientSection g p j a y) ∧
        ∀ (t : ℝ) (ht : 0 < t) (x : M),
          Tendsto (fun ε => if h : 0 < t - ε then
              smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
              else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p a)) := by
  obtain ⟨U, hU, hpU, hUt, h⟩ :=
    exists_radial_gaussian_column_weak_limit_and_integral_bound g o p N
  refine ⟨U, hU, hpU, hUt, fun χ hχ hχp hs a => ?_⟩
  obtain ⟨P, hform, hL1, hweak⟩ := h χ hχ hχp hs a
  exact ⟨P, fun s _ y => hform s y, fun t ht x =>
    tendsto_twoFormHeat_shifted_column g o P p a t ht x (hweak t ht x) hL1⟩

end IndexTheory.Analysis
