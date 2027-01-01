import IndexTheory.Analysis.FramedGaussianBanachApproximation
import IndexTheory.Analysis.TwoFormHeatKernelPairingContinuity
import IndexTheory.Analysis.TwoFormHeatShiftedInitialLimit
import IndexTheory.Analysis.BundleGaussianPolynomial

/-! # The time-shifted initial value of a global Gaussian column

Let `χ` be a continuous cut-off equal to one at the centre `p` and supported in
the target of the orthonormal exponential chart at `p`, and let `α j` be global
smooth two-forms. A family of global smooth two-forms `P s` which for positive
times is the cut-off Gaussian column
`P s y = χ(y) · heatKernel s (-(chart y)) · Σ_{j ≤ N} s^j • α j y`
has the following initial behaviour: its pairing with a fixed positive-time row
of the actual heat kernel converges to `K(t, x, p) (α 0 p)`, its fibrewise L¹
norm is bounded for small positive times, and therefore its heat flow at the
moving time `t - ε` converges at every point `x` to `K(t, x, p) (α 0 p)`.

The second main theorem states the same conclusion for a column written as a
bundle Gaussian polynomial `(4πs)^(-n/2) exp(-e/(2s)) Σ_{j ≤ N} s^j • β j` with
an energy function `e` equal to half the squared chart norm on the support of
`χ` and coefficients `β j = χ • α j`.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis

local notation "heatK" => DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel

private theorem gaussianColumn_fiberNorm_eq_norm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ u, Real.sqrt (D.inner u u) = ‖e u‖ := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  refine ⟨e, fun u => ?_⟩
  rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem gaussianColumn_fiberNorm_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (c : ℝ) (v : V) :
    Real.sqrt (D.inner (c • v) (c • v)) = |c| * Real.sqrt (D.inner v v) := by
  obtain ⟨e, he⟩ := gaussianColumn_fiberNorm_eq_norm D
  rw [he, he, map_smul, norm_smul, Real.norm_eq_abs]

private theorem gaussianColumn_fiberNorm_sum_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*} (s : Finset ι)
    (v : ι → V) :
    Real.sqrt (D.inner (∑ j ∈ s, v j) (∑ j ∈ s, v j)) ≤
      ∑ j ∈ s, Real.sqrt (D.inner (v j) (v j)) := by
  obtain ⟨e, he⟩ := gaussianColumn_fiberNorm_eq_norm D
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
private theorem gaussianColumn_fiber_inner (x : M)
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
private theorem gaussianColumn_continuous_fiberNorm (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [gaussianColumn_fiber_inner]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] in
private theorem gaussianColumn_integrable_fiberNorm (α : DifferentialForm I M 2) :
    Integrable (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (gaussianColumn_continuous_fiberNorm g α).continuousOn.integrableOn_compact
    isCompact_univ

omit [I.Boundaryless] [T2Space M] in
/-- A polynomial in the time `s ∈ [0, 1]` with smooth form coefficients has a
fibre norm bounded uniformly in the time and in the point; a scalar factor
comes out with its absolute value. -/
private theorem gaussianColumn_pointwise_bound (N : ℕ) (α : ℕ → DifferentialForm I M 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (c : ℝ) (y : M),
      Real.sqrt ((twoFormMetricData g y).inner
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
        (c • ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤ B * |c| := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ y,
      Real.sqrt ((twoFormMetricData g y).inner (α j y) (α j y)) ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (gaussianColumn_continuous_fiberNorm g (α j)).continuousOn
    exact ⟨C, fun y => (le_abs_self _).trans (hC y (mem_univ y))⟩
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (N + 1), |C j|,
    Finset.sum_nonneg (fun j _ => abs_nonneg _), fun s hs0 hs1 c y => ?_⟩
  have hsum : Real.sqrt ((twoFormMetricData g y).inner
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
      (∑ j ∈ Finset.range (N + 1), s ^ j • α j y)) ≤
      ∑ j ∈ Finset.range (N + 1), |C j| := by
    refine (gaussianColumn_fiberNorm_sum_le (twoFormMetricData g y) (Finset.range (N + 1))
      (fun j => s ^ j • α j y)).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hj := gaussianColumn_fiberNorm_smul (twoFormMetricData g y) (s ^ j) (α j y)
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
      gaussianColumn_fiberNorm_smul (twoFormMetricData g y) c _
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

omit [FiniteDimensional ℝ E] in
open DifferentialGeometry.Analysis.Parabolic.Euclidean in
/-- The Euclidean heat kernel in closed form (copied from the pinned library,
where it is private). -/
private theorem gaussianColumn_heatKernel_eq_rpow {t : ℝ} (ht : 0 < t) (z : E) :
    heatKernel t z = (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hsqrt : (Real.sqrt t) ^ Module.finrank ℝ E =
      t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  unfold heatKernel heatScale baseHeat baseHeatMass
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt ht.le, hsqrt]
  have he : -(4 : ℝ)⁻¹ * (t⁻¹ * ‖z‖ ^ 2) = -‖z‖ ^ 2 / (4 * t) := by ring
  rw [he]
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [hpi, ← mul_assoc]
  congr 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) ht.le,
    mul_inv_rev]

omit [FiniteDimensional ℝ E] in
private theorem gaussianColumn_continuous_heatKernel (s : ℝ) :
    Continuous (fun z : E => heatK s (-z)) := by
  unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
  fun_prop

omit [CompactSpace M] [T2Space M] in
/-- The cut-off Gaussian in the orthonormal exponential chart is a global
continuous function. -/
private theorem gaussianColumn_continuous_cutoff_gaussian
    (g : SmoothRiemannianMetric I M) (p : M) (χ : M → ℝ) (hχ : Continuous χ)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target) (s : ℝ) :
    Continuous (fun y => χ y * heatK s (-((framedExpDiffeo g p).symm y))) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · have h1 : ContinuousAt (fun y => (framedExpDiffeo g p).symm y) y :=
      (framedExpDiffeo g p).contMDiffOn_invFun.continuousOn.continuousAt
        ((framedExpDiffeo g p).open_target.mem_nhds (hχs hy))
    have h2 : ContinuousAt (fun y => heatK s (-((framedExpDiffeo g p).symm y))) y :=
      (gaussianColumn_continuous_heatKernel (E := E) s).continuousAt.comp h1
    exact hχ.continuousAt.mul h2
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContinuousAt (fun _ : M => (0 : ℝ)) y := continuousAt_const
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz, zero_mul]

/-- The total mass of the cut-off Gaussian is eventually at most two. -/
private theorem gaussianColumn_eventually_gaussian_mass_le (g : SmoothRiemannianMetric I M)
    (p : M) (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ y, |χ y * heatK s (-((framedExpDiffeo g p).symm y))|
      ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ 2 := by
  have hsupp : tsupport (fun y => |χ y|) ⊆ (framedExpDiffeo g p).target := by
    have he : Function.support (fun y => |χ y|) = Function.support χ := by
      ext y
      simp only [Function.mem_support, ne_eq, abs_eq_zero]
    rw [tsupport, he]
    exact hχs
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

/-- The pairing of a cut-off Gaussian column with a fixed positive-time row of
the actual heat kernel converges to the kernel column at the centre applied to
the value of the leading coefficient there. -/
theorem tendsto_integral_twoFormHeatKernel_framed_gaussian_column
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : M) (N : ℕ) (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (α : ℕ → DifferentialForm I M 2) (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s : ℝ, 0 < s → ∀ y : M, P s y =
      (χ y * heatK s (-((framedExpDiffeo g p).symm y))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
    (t : ℝ) (ht : 0 < t) (x : M) :
    Tendsto (fun ε => ∫ y, twoFormHeatKernel g o t ht x y (P ε y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p (α 0 p))) := by
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial g p N χ
    (fun j y => twoFormHeatKernel g o t ht x y (α j y)) hχ
    (HasCompactSupport.of_compactSpace χ) hχp hχs
    (fun j _ => continuous_twoFormHeatKernel_apply g o t ht x (α j))
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hP s hs y, map_smul, map_sum]

/-- A cut-off Gaussian column has a fibrewise L¹ norm which stays bounded for
small positive times. -/
theorem exists_eventually_integral_fiberNorm_framed_gaussian_column_le
    (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ) (χ : M → ℝ) (hχ : Continuous χ)
    (hχp : χ p = 1) (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (α : ℕ → DifferentialForm I M 2) (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s : ℝ, 0 < s → ∀ y : M, P s y =
      (χ y * heatK s (-((framedExpDiffeo g p).symm y))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • α j y) :
    ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B := by
  obtain ⟨B, hB0, hB⟩ := gaussianColumn_pointwise_bound g N α
  refine ⟨B * 2, ?_⟩
  filter_upwards [gaussianColumn_eventually_gaussian_mass_le g p χ hχ hχp hχs,
    Ioc_mem_nhdsGT zero_lt_one] with s hmass hs01
  have hGint : Integrable (fun y => |χ y * heatK s (-((framedExpDiffeo g p).symm y))|)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    simpa using (gaussianColumn_continuous_cutoff_gaussian g p χ hχ hχs
      s).abs.continuousOn.integrableOn_compact isCompact_univ
  have hpt (y : M) : Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y)) ≤
      B * |χ y * heatK s (-((framedExpDiffeo g p).symm y))| := by
    have h := hB s hs01.1.le hs01.2 (χ y * heatK s (-((framedExpDiffeo g p).symm y))) y
    rw [← hP s hs01.1 y] at h
    exact h
  calc
    ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P s y) (P s y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤
        ∫ y, B * |χ y * heatK s (-((framedExpDiffeo g p).symm y))|
          ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_mono (gaussianColumn_integrable_fiberNorm g (P s)) (hGint.const_mul B) hpt
    _ = B * ∫ y, |χ y * heatK s (-((framedExpDiffeo g p).symm y))|
          ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hmass hB0

/-- The time-shifted initial limit of a cut-off Gaussian column written with
the Euclidean heat kernel in the orthonormal exponential chart. -/
theorem tendsto_twoFormHeat_framed_gaussian_column_shifted
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : M) (N : ℕ) (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (α : ℕ → DifferentialForm I M 2) (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s : ℝ, 0 < s → ∀ y : M, P s y =
      (χ y * heatK s (-((framedExpDiffeo g p).symm y))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • α j y)
    (t : ℝ) (ht : 0 < t) (x : M) :
    Tendsto (fun ε => if h : 0 < t - ε then
        smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p (α 0 p))) :=
  tendsto_twoFormHeat_shifted_column g o P p (α 0 p) t ht x
    (tendsto_integral_twoFormHeatKernel_framed_gaussian_column g o p N χ hχ hχp hχs α P hP
      t ht x)
    (exists_eventually_integral_fiberNorm_framed_gaussian_column_le g p N χ hχ hχp hχs α P hP)

omit [CompactSpace M] [T2Space M] in
/-- A bundle Gaussian polynomial whose energy is half the squared chart norm on
the support of the cut-off, and whose coefficients carry the cut-off, is the
cut-off Gaussian column written with the Euclidean heat kernel. -/
theorem bundleGaussianPolynomial_eq_framed_gaussian_column
    (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ) (χ e : M → ℝ)
    (he : ∀ y ∈ tsupport χ, e y = ‖(framedExpDiffeo g p).symm y‖ ^ 2 / 2)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j y, β j y = χ y • α j y)
    {s : ℝ} (hs : 0 < s) (y : M) :
    bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y =
      (χ y * heatK s (-((framedExpDiffeo g p).symm y))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • α j y := by
  have hsum : ∑ k ∈ Finset.range (N + 1), s ^ k • β k y =
      χ y • ∑ k ∈ Finset.range (N + 1), s ^ k • α k y := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hβ k y, smul_comm]
  change ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-e y / (2 * s))) •
    ∑ k ∈ Finset.range (N + 1), s ^ k • β k y = _
  rw [hsum, smul_smul]
  by_cases hy : y ∈ tsupport χ
  · have hexp : -‖(framedExpDiffeo g p).symm y‖ ^ 2 / (4 * s) =
        -(‖(framedExpDiffeo g p).symm y‖ ^ 2 / 2) / (2 * s) := by ring
    have hk : heatK s (-((framedExpDiffeo g p).symm y)) =
        (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e y / (2 * s)) := by
      rw [gaussianColumn_heatKernel_eq_rpow hs, norm_neg, hexp, he y hy]
    rw [hk, mul_comm (χ y)]
  · have hχy : χ y = 0 := by
      by_contra hn
      exact hy (subset_closure hn)
    rw [hχy, mul_zero, zero_mul]

/-- The time-shifted initial limit of a global Gaussian column in hypothesis
form: the column is a bundle Gaussian polynomial with an energy equal to half
the squared chart norm on the support of the cut-off and with cut-off
coefficients `β j = χ • α j`. -/
theorem tendsto_twoFormHeat_gaussian_column_shifted
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : M) (N : ℕ) (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (e : M → ℝ) (he : ∀ y ∈ tsupport χ, e y = ‖(framedExpDiffeo g p).symm y‖ ^ 2 / 2)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j y, β j y = χ y • α j y)
    (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s : ℝ, 0 < s → ∀ y : M, P s y =
      bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y)
    (t : ℝ) (ht : 0 < t) (x : M) :
    Tendsto (fun ε => if h : 0 < t - ε then
        smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p (α 0 p))) :=
  tendsto_twoFormHeat_framed_gaussian_column_shifted g o p N χ hχ hχp hχs α P
    (fun s hs y => (hP s hs y).trans
      (bundleGaussianPolynomial_eq_framed_gaussian_column g p N χ e he α β hβ hs y))
    t ht x

end IndexTheory.Analysis
