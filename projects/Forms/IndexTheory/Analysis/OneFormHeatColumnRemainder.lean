import IndexTheory.Analysis.OneFormHeatPointwiseBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The column remainder engine for the one-form heat kernel

One-form (`k = 1`) ports of `TwoFormHeatDuhamelBounds`, `TwoFormHeatColumnRemainder` and
`TwoFormHeatShiftedInitialLimit` on closed oriented four-manifolds: a smooth family solving the
forced one-form heat equation with forcing bounds `‖F_s‖ ≤ A s²`, `‖(Δ₁ + c₀)²F_s‖ ≤ A`, whose
shifted heat flow tends to `k` at `x`, satisfies `|k − P_t(x)| ≤ C A t`.
-/

-- ported from TwoFormHeatDuhamelBounds

/-! # A small-time bound for actual two-form heat correction integrals -/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace

namespace IndexTheory
open Analysis
private theorem metric_integral_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V)
    (f : ℝ → V) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hf : IntervalIntegrable f volume 0 t)
    (hb : ∀ s ∈ Set.Ioc 0 t, D.inner (f s) (f s) ≤ B ^ 2) :
    D.inner (∫ s in 0..t, f s) (∫ s in 0..t, f s) ≤ (B * t) ^ 2 := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (v : V) : D.inner v v = ‖e v‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have hc : e (∫ s in 0..t, f s) = ∫ s in 0..t, e (f s) :=
    (e.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm
  rw [hn, hc]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := B) (f := fun s => e (f s)) (by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact (sq_le_sq₀ (norm_nonneg _) hB).mp (by simpa only [hn] using hb s hs))
  simpa only [sub_zero, abs_of_nonneg ht] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form (α : DifferentialForm I M 1) (x : M) :
    riemannianFiberNormSq g 0 1 x ((smoothFormToTensor g α).toSection x) =
      (oneFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    oneFormMetricData_inner, heval]

/-- The Duhamel correction is O(t), uniformly in the output point, when the
same smooth forcing has an O(s²) L² bound and a uniform fourth-order shifted
Hodge bound. This estimate does not assert that a geometric parametrix supplies
these forcing bounds or identify the correction with a kernel remainder. -/
theorem exists_oneFormHeat_duhamel_fiberNormSq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (F : ℝ → DifferentialForm I M 1)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 1 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2)
          (F s))‖ ≤ A) → ∀ x : M,
      let f := fun s => if hs : 0 < t - s then
        smoothOneFormHeatSemigroup g o (t - s) hs (smoothFormToAlternatingL2 g 1 (F s)) x
        else 0
      IntervalIntegrable f volume 0 t →
      (oneFormMetricData g x).inner (∫ s in 0..t, f s) (∫ s in 0..t, f s) ≤
        (C * A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hearly⟩ := exists_uniform_oneFormHeat_smallTime_fiberNormSq_bound g o
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_oneFormHeat_smoothInput_fiberNormSq_bound g o
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun A hA F t ht ht1 hF hLF x hf => ?_⟩
  apply metric_integral_bound (oneFormMetricData g x) _ ht.le
    (mul_nonneg (add_nonneg hC₀ hC₁) hA) hf
  intro s hs
  by_cases hst : s < t
  · have hr : 0 < t - s := sub_pos.mpr hst
    rw [dite_eq_left hr]
    rw [← tensor_fiber_form]
    have hs0 : 0 ≤ s := hs.1.le
    have hr1 : t - s ≤ 1 := by linarith [hs.1]
    by_cases hsmall : s ≤ t - s
    · have hbase := hearly (t - s) hr hr1 (smoothFormToAlternatingL2 g 1 (F s)) x
      have hb := hF s ⟨hs.1, hst⟩
      have hratio : (C₀ / (t - s) ^ 2) * (A * s ^ 2) ≤ C₀ * A := by
        have hsquare := pow_le_pow_left₀ hs0 hsmall 2
        calc
          _ = (C₀ * A) * (s ^ 2 / (t - s) ^ 2) := by ring
          _ ≤ (C₀ * A) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (sq_pos_of_pos hr)).mpr hsquare) (mul_nonneg hC₀ hA)
          _ = _ := mul_one _
      calc
        _ ≤ (C₀ / (t - s) ^ 2) ^ 2 * (A * s ^ 2) ^ 2 := hbase.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
        _ = ((C₀ / (t - s) ^ 2) * (A * s ^ 2)) ^ 2 := by ring
        _ ≤ (C₀ * A) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
        _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₀ hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hA) 2
    · have hbase := hlate (t - s) hr (F s) x
      have hb := hLF s ⟨hs.1, hst⟩
      calc
        _ ≤ C₁ ^ 2 * A ^ 2 := hbase.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
        _ = (C₁ * A) ^ 2 := by ring
        _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₁ hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hA) 2
  · have he : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    rw [dite_eq_right (show ¬ (0 : ℝ) < t - t by linarith)]
    simpa only [MetricFiberData.inner, map_zero, LinearMap.zero_apply] using
      (sq_nonneg ((C₀ + C₁) * A))

end IndexTheory

-- ported from TwoFormHeatColumnRemainder

/-! # The pointwise Duhamel remainder bound for heat-kernel columns

A smooth family `P` that solves the Hodge heat equation up to a forcing `F`
and whose heat-evolved early values converge at a point `x` to a covector `k`
differs from `k` at time `t` by `O(A * t)` in the fibre metric at `x`, where
`A` controls the forcing. The proof pairs with the evaluation adjoint, so that
no Bochner integral has to be evaluated pointwise.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace

namespace IndexTheory
open Analysis

/-- A scalar function on `(0,t)` with bounded derivative and one-sided limits at
both ends moves by at most the bound times the length of the interval. -/
private theorem abs_sub_le_of_deriv_bound {Φ Φ' : ℝ → ℝ} {t B a b : ℝ}
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt Φ (Φ' s) s)
    (hb : ∀ s ∈ Set.Ioo 0 t, |Φ' s| ≤ B) (ht : 0 < t)
    (h0 : Filter.Tendsto Φ (𝓝[>] 0) (𝓝 a))
    (h1 : Filter.Tendsto Φ (𝓝[<] t) (𝓝 b)) :
    |b - a| ≤ B * t := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (t / 2) ⟨by linarith, by linarith⟩)
  have hstep : ∀ ε s₁, 0 < ε → ε ≤ s₁ → s₁ < t → |Φ s₁ - Φ ε| ≤ B * t := by
    intro ε s₁ hε hεs hs
    have hsub : Set.Icc ε s₁ ⊆ Set.Ioo 0 t :=
      fun r hr => ⟨hε.trans_le hr.1, hr.2.trans_lt hs⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := Φ) (f' := Φ')
      (a := ε) (b := s₁) (C := B)
      (fun r hr => (hd r (hsub hr)).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        exact hb r (hsub (Set.Ico_subset_Icc_self hr)))
      s₁ (Set.right_mem_Icc.mpr hεs)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hmid : ∀ s₁ ∈ Set.Ioo 0 t, |Φ s₁ - a| ≤ B * t := by
    intro s₁ hs
    have hlim : Filter.Tendsto (fun ε => |Φ s₁ - Φ ε|) (𝓝[>] 0) (𝓝 |Φ s₁ - a|) :=
      (tendsto_const_nhds.sub h0).abs
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
    exact hstep ε s₁ hε.1 hε.2.le hs.2
  have hlim : Filter.Tendsto (fun s => |Φ s - a|) (𝓝[<] t) (𝓝 |b - a|) :=
    (h1.sub tendsto_const_nhds).abs
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact hmid s hs

private theorem le_sq_of_le_sqrt_mul {q K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K)
    (h : q ≤ Real.sqrt q * K) : q ≤ K ^ 2 := by
  have hr := Real.sqrt_nonneg q
  have hsq := Real.sq_sqrt hq
  by_cases hle : Real.sqrt q ≤ K
  · calc
      q = Real.sqrt q ^ 2 := hsq.symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ hr hle 2
  · have hlt : K < Real.sqrt q := lt_of_not_ge hle
    have hmul : Real.sqrt q * K < Real.sqrt q * Real.sqrt q :=
      mul_lt_mul_of_pos_left hlt (hK.trans_lt hlt)
    nlinarith

private theorem metric_inner_add_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (a b : V) :
    D.inner (a + b) (a + b) ≤ 2 * D.inner a a + 2 * D.inner b b := by
  have h := D.inner_nonneg (a - b)
  have hs := D.inner_comm a b
  simp only [MetricFiberData.inner, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at h hs ⊢
  linarith

private theorem metric_abs_inner_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : D.inner v v ≤ a ^ 2)
    (hw : D.inner w w ≤ b ^ 2) : |D.inner v w| ≤ a * b := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : D.inner u u = ‖e u‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have hva : ‖e v‖ ≤ a := (sq_le_sq₀ (norm_nonneg _) ha).mp (by rw [← hn]; exact hv)
  have hwb : ‖e w‖ ≤ b := (sq_le_sq₀ (norm_nonneg _) hb).mp (by rw [← hn]; exact hw)
  rw [← he, MetricFiberData.ofInnerProductSpace_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hva hwb (norm_nonneg _) ha)

private theorem tendsto_of_metric_inner_tendsto_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*}
    {l : Filter ι} (G : ι → V) (p : V)
    (h : Filter.Tendsto (fun i => D.inner (G i - p) (G i - p)) l (𝓝 0)) :
    Filter.Tendsto G l (𝓝 p) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : D.inner u u = ‖e u‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have h1 : Filter.Tendsto (fun i => ‖e (G i - p)‖) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun i => ?_
    change Real.sqrt (D.inner (G i - p) (G i - p)) = ‖e (G i - p)‖
    rw [hn, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Filter.Tendsto (fun i => e (G i - p)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h1
  have h3 : Filter.Tendsto (fun i => e.symm (e (G i - p))) l (𝓝 (e.symm 0)) :=
    (e.symm.continuous.tendsto 0).comp h2
  rw [map_zero] at h3
  apply tendsto_sub_nhds_zero_iff.mp
  refine h3.congr fun i => ?_
  exact e.symm_apply_apply _

private theorem inner_formalAdjoint_cancel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : V →ₗ.[ℝ] V) (hA : A.IsFormalAdjoint A)
    (e u R Lu : V) (he : e ∈ A.domain) (hu : u ∈ A.domain) (hLu : A ⟨u, hu⟩ = Lu) :
    ⟪e, R - Lu⟫_ℝ + ⟪- -A ⟨e, he⟩, u⟫_ℝ = ⟪e, R⟫_ℝ := by
  have h : ⟪A ⟨e, he⟩, u⟫_ℝ = ⟪e, A ⟨u, hu⟩⟫_ℝ := hA ⟨e, he⟩ ⟨u, hu⟩
  rw [hLu] at h
  rw [neg_neg, inner_sub_right, h]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form_cr (α : DifferentialForm I M 1) (x : M) :
    riemannianFiberNormSq g 0 1 x ((smoothFormToTensor g α).toSection x) =
      (oneFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    oneFormMetricData_inner, heval]

/-- The actual L² Hodge operator is symmetric on its domain. -/
theorem hodgeLaplacianOneFormL2_isFormalAdjoint :
    (hodgeLaplacianOneFormL2 g).IsFormalAdjoint (hodgeLaplacianOneFormL2 g) := by
  have hA := hodgeLaplacianOneFormL2_isSelfAdjoint g
  have h := LinearPMap.adjoint_isFormalAdjoint (hodgeLaplacianOneFormL2_dense_domain g)
  change (hodgeLaplacianOneFormL2 g).adjoint = hodgeLaplacianOneFormL2 g at hA
  rwa [hA] at h

/-- The evaluation adjoint at a later time is the heat flow of the evaluation
adjoint at an earlier positive time. -/
theorem oneFormHeatEvaluationAdjoint_eq_heatSemigroup (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (x : M) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatEvaluationAdjoint g o b hb x w =
      oneFormHeatSemigroup g o (b - a) (oneFormHeatEvaluationAdjoint g o a ha x w) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = a + r := ⟨b - a, by ring⟩
  have hr : 0 ≤ r := by linarith
  rw [add_sub_cancel_left]
  apply ext_inner_right ℝ
  intro f
  have hsym : ⟪oneFormHeatSemigroup g o r (oneFormHeatEvaluationAdjoint g o a ha x w), f⟫_ℝ =
      ⟪oneFormHeatEvaluationAdjoint g o a ha x w, oneFormHeatSemigroup g o r f⟫_ℝ :=
    (oneFormHeatSemigroup_isSelfAdjoint g o hr).isSymmetric _ _
  rw [hsym, oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluationAdjoint_inner,
    oneFormHeatEvaluation_apply, oneFormHeatEvaluation_apply,
    smoothOneFormHeatSemigroup_apply_add g o a r ha hr f]

/-- The evaluation adjoint takes values in the domain of the L² Hodge operator. -/
theorem oneFormHeatEvaluationAdjoint_mem_hodgeLaplacianOneFormL2_domain (τ : ℝ) (hτ : 0 < τ)
    (x : M) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatEvaluationAdjoint g o τ hτ x w ∈ (hodgeLaplacianOneFormL2 g).domain := by
  rw [oneFormHeatEvaluationAdjoint_eq_heatSemigroup g o (τ / 2) τ (half_pos hτ) hτ
    (by linarith) x w]
  exact oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o (by linarith) _

/-- The evaluation adjoint solves the L² Hodge heat equation in its time variable. -/
theorem hasDerivAt_oneFormHeatEvaluationAdjoint (τ : ℝ) (hτ : 0 < τ)
    (x : M) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    HasDerivAt (fun r => if hr : 0 < r then oneFormHeatEvaluationAdjoint g o r hr x w else 0)
      (-hodgeLaplacianOneFormL2 g ⟨oneFormHeatEvaluationAdjoint g o τ hτ x w,
        oneFormHeatEvaluationAdjoint_mem_hodgeLaplacianOneFormL2_domain g o τ hτ x w⟩) τ := by
  have ha : 0 < τ / 2 := half_pos hτ
  have hat : τ / 2 < τ := half_lt_self hτ
  have hd := (oneFormHeatSemigroup_hasDerivAt g o (sub_pos.mpr hat)
    (oneFormHeatEvaluationAdjoint g o (τ / 2) ha x w)).comp_sub_const τ (τ / 2)
  have he : (fun r => if hr : 0 < r then oneFormHeatEvaluationAdjoint g o r hr x w else 0)
      =ᶠ[𝓝 τ] fun r => oneFormHeatSemigroup g o (r - τ / 2)
        (oneFormHeatEvaluationAdjoint g o (τ / 2) ha x w) := by
    filter_upwards [eventually_gt_nhds hat] with r hr
    rw [dite_eq_left (ha.trans hr)]
    exact oneFormHeatEvaluationAdjoint_eq_heatSemigroup g o (τ / 2) r ha (ha.trans hr) hr.le x w
  have hval : oneFormHeatSemigroup g o (τ - τ / 2)
      (oneFormHeatEvaluationAdjoint g o (τ / 2) ha x w) =
        oneFormHeatEvaluationAdjoint g o τ hτ x w :=
    (oneFormHeatEvaluationAdjoint_eq_heatSemigroup g o (τ / 2) τ ha hτ hat.le x w).symm
  have hderiv : -hodgeLaplacianOneFormL2 g ⟨oneFormHeatSemigroup g o (τ - τ / 2)
        (oneFormHeatEvaluationAdjoint g o (τ / 2) ha x w),
        oneFormHeatSemigroup_mem_hodgeLaplacianOneFormL2_domain g o (sub_pos.mpr hat) _⟩ =
      -hodgeLaplacianOneFormL2 g ⟨oneFormHeatEvaluationAdjoint g o τ hτ x w,
        oneFormHeatEvaluationAdjoint_mem_hodgeLaplacianOneFormL2_domain g o τ hτ x w⟩ :=
    congrArg (fun u => -hodgeLaplacianOneFormL2 g u) (Subtype.ext hval)
  rw [← hderiv]
  exact hd.congr_of_eventuallyEq he

/-- Pairing a strong solution of the forced Hodge heat equation with the
backward heat evolution at a point differentiates to the heat-evolved forcing
alone: the two Hodge terms cancel by symmetry. -/
theorem hasDerivAt_oneFormHeat_pairing (P : ℝ → DifferentialForm I M 1)
    (R : (tensorL2AlternatingProjection g 1).range) {t s : ℝ} (hs : 0 < t - s)
    (hP : HasDerivAt (fun r => smoothFormToAlternatingL2 g 1 (P r))
      (R - smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o (P s))) s)
    (x : M) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    HasDerivAt (fun r => (oneFormMetricData g x).inner w (if h : 0 < t - r then
        smoothOneFormHeatSemigroup g o (t - r) h (smoothFormToAlternatingL2 g 1 (P r)) x
        else 0))
      ((oneFormMetricData g x).inner w (smoothOneFormHeatSemigroup g o (t - s) hs R x)) s := by
  have hadj := (hasDerivAt_oneFormHeatEvaluationAdjoint g o (t - s) hs x w).comp_const_sub t s
  have hin := hadj.inner ℝ hP
  have hfun : (fun r => (oneFormMetricData g x).inner w (if h : 0 < t - r then
        smoothOneFormHeatSemigroup g o (t - r) h (smoothFormToAlternatingL2 g 1 (P r)) x
        else 0)) = fun r =>
      ⟪(if h : 0 < t - r then oneFormHeatEvaluationAdjoint g o (t - r) h x w else 0),
        smoothFormToAlternatingL2 g 1 (P r)⟫_ℝ := by
    funext r
    by_cases h : 0 < t - r
    · rw [dite_eq_left h, dite_eq_left h, oneFormHeatEvaluationAdjoint_inner,
        oneFormHeatEvaluation_apply]
    · rw [dite_eq_right h, dite_eq_right h, inner_zero_left]
      simp only [MetricFiberData.inner, map_zero]
  have hval : ⟪(if h : 0 < t - s then oneFormHeatEvaluationAdjoint g o (t - s) h x w else 0),
        R - smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o (P s))⟫_ℝ +
      ⟪- -hodgeLaplacianOneFormL2 g ⟨oneFormHeatEvaluationAdjoint g o (t - s) hs x w,
        oneFormHeatEvaluationAdjoint_mem_hodgeLaplacianOneFormL2_domain g o (t - s) hs x w⟩,
        smoothFormToAlternatingL2 g 1 (P s)⟫_ℝ =
      (oneFormMetricData g x).inner w (smoothOneFormHeatSemigroup g o (t - s) hs R x) := by
    rw [dite_eq_left hs, inner_formalAdjoint_cancel (hodgeLaplacianOneFormL2 g)
      (hodgeLaplacianOneFormL2_isFormalAdjoint g) _ _ R _ _
      (smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o (P s))
      (hodgeLaplacianOneFormL2_smoothFormToAlternatingL2 g o (P s)),
      oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluation_apply]
  rw [hfun, ← hval]
  exact hin

private theorem forcing_bound {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hearly : ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 1).range) (x : M),
        riemannianFiberNormSq g 0 1 x
          ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)).toSection x) ≤
            (C₀ / t ^ 2) ^ 2 * ‖f‖ ^ 2)
    (hlate : ∀ (t : ℝ) (ht : 0 < t) (α : DifferentialForm I M 1) (x : M),
      riemannianFiberNormSq g 0 1 x
        ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht
          (smoothFormToAlternatingL2 g 1 α))).toSection x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 1
          (((metricHodgeLaplacianOneForm g o +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) α)‖ ^ 2)
    {A : ℝ} (hA : 0 ≤ A) (α : DifferentialForm I M 1) {t s : ℝ} (hs0 : 0 < s) (hst : s < t)
    (ht1 : t ≤ 1) (hF : ‖smoothFormToAlternatingL2 g 1 α‖ ≤ A * s ^ 2)
    (hLF : ‖smoothFormToAlternatingL2 g 1
      (((metricHodgeLaplacianOneForm g o +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) α)‖ ≤ A)
    (x : M) :
    (oneFormMetricData g x).inner
      (smoothOneFormHeatSemigroup g o (t - s) (sub_pos.mpr hst)
        (smoothFormToAlternatingL2 g 1 α) x)
      (smoothOneFormHeatSemigroup g o (t - s) (sub_pos.mpr hst)
        (smoothFormToAlternatingL2 g 1 α) x) ≤ ((C₀ + C₁) * A) ^ 2 := by
  have hr : 0 < t - s := sub_pos.mpr hst
  rw [← tensor_fiber_form_cr]
  have hr1 : t - s ≤ 1 := by linarith
  by_cases hsmall : s ≤ t - s
  · have hbase := hearly (t - s) hr hr1 (smoothFormToAlternatingL2 g 1 α) x
    have hratio : (C₀ / (t - s) ^ 2) * (A * s ^ 2) ≤ C₀ * A := by
      have hsquare := pow_le_pow_left₀ hs0.le hsmall 2
      calc
        _ = (C₀ * A) * (s ^ 2 / (t - s) ^ 2) := by ring
        _ ≤ (C₀ * A) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (sq_pos_of_pos hr)).mpr hsquare) (mul_nonneg hC₀ hA)
        _ = _ := mul_one _
    calc
      _ ≤ (C₀ / (t - s) ^ 2) ^ 2 * (A * s ^ 2) ^ 2 := hbase.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _))
      _ = ((C₀ / (t - s) ^ 2) * (A * s ^ 2)) ^ 2 := by ring
      _ ≤ (C₀ * A) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
      _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₀ hA)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hA) 2
  · have hbase := hlate (t - s) hr α x
    calc
      _ ≤ C₁ ^ 2 * A ^ 2 := hbase.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLF 2) (sq_nonneg _))
      _ = (C₁ * A) ^ 2 := by ring
      _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₁ hA)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hA) 2

private theorem terminal_pointwise {C₁ : ℝ}
    (hlate : ∀ (t : ℝ) (ht : 0 < t) (α : DifferentialForm I M 1) (x : M),
      riemannianFiberNormSq g 0 1 x
        ((smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht
          (smoothFormToAlternatingL2 g 1 α))).toSection x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 1
          (((metricHodgeLaplacianOneForm g o +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) α)‖ ^ 2)
    (α β : DifferentialForm I M 1) (τ : ℝ) (hτ : 0 < τ) (x : M) :
    (oneFormMetricData g x).inner
        (smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 α) x - β x)
        (smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 α) x - β x) ≤
      2 * (C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 1
          (((metricHodgeLaplacianOneForm g o +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) α) -
        smoothFormToAlternatingL2 g 1
          (((metricHodgeLaplacianOneForm g o +
            (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) β)‖ ^ 2) +
        2 * riemannianFiberNormSq g 0 1 x ((smoothFormToTensor g
          (smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 β) -
            β)).toSection x) := by
  have hsplit : smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 α) x - β x =
      (smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 (α - β))) x +
        (smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 β) - β) x := by
    rw [map_sub, map_sub, DifferentialForm.sub_apply, DifferentialForm.sub_apply]
    module
  have hnorm : smoothFormToAlternatingL2 g 1
      (((metricHodgeLaplacianOneForm g o +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) (α - β)) =
      smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) α) -
      smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) β) := by
    rw [map_sub, map_sub]
  have h := hlate τ hτ (α - β) x
  rw [hnorm] at h
  rw [hsplit]
  refine (metric_inner_add_le (oneFormMetricData g x) _ _).trans ?_
  rw [← tensor_fiber_form_cr g, ← tensor_fiber_form_cr g]
  linarith

/-- If the fourth-order shifted Hodge image of a smooth family is L²-continuous
from the left at time `t`, then its backward heat evolution converges at every
point to the terminal value. -/
theorem tendsto_oneFormHeat_terminal (P : ℝ → DifferentialForm I M 1) (t : ℝ)
    (hterm : ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 1
      (((metricHodgeLaplacianOneForm g o +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2) (P s)))
      (Set.Iic t) t) (x : M) :
    Filter.Tendsto (fun s => if h : 0 < t - s then
        smoothOneFormHeatSemigroup g o (t - s) h (smoothFormToAlternatingL2 g 1 (P s)) x
        else 0) (𝓝[<] t) (𝓝 (P t x)) := by
  obtain ⟨C₁, -, hlate⟩ := exists_uniform_oneFormHeat_smoothInput_fiberNormSq_bound g o
  apply tendsto_of_metric_inner_tendsto_zero (oneFormMetricData g x)
  have h1 := ((((hterm.mono Set.Iio_subset_Iic_self).tendsto.sub_const
    (smoothFormToAlternatingL2 g 1
      (((metricHodgeLaplacianOneForm g o +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2)
        (P t)))).norm.pow 2).const_mul (C₁ ^ 2)).const_mul 2
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero] at h1
  have hshift : Filter.Tendsto (fun s => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (tendsto_const_nhds (x := t) (f := 𝓝 t)).sub (Filter.tendsto_id (x := 𝓝 t))
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hs))
  have h2 := (((tendstoUniformly_oneFormHeat_covariantDerivative_zero g o 0
    (P t)).tendsto_at x).comp hshift).const_mul 2
  rw [mul_zero] at h2
  have h2' : Filter.Tendsto (fun s => 2 * (if hτ : 0 < t - s then
      riemannianFiberNormSq g 0 1 x ((smoothFormToTensor g
        (smoothOneFormHeatSemigroup g o (t - s) hτ (smoothFormToAlternatingL2 g 1 (P t)) -
          P t)).toSection x) else 0)) (𝓝[<] t) (𝓝 0) := h2
  have hsum := h1.add h2'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun s => (oneFormMetricData g x).inner_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hτ : 0 < t - s := sub_pos.mpr (Set.mem_Iio.mp hs)
  rw [dite_eq_left hτ, dite_eq_left hτ]
  exact terminal_pointwise g o hlate (P s) (P t) (t - s) hτ x

/-- **Pointwise Duhamel remainder bound for heat-kernel columns.** Let `P` be a
smooth family solving the Hodge heat equation in L² on `(0,t)` up to a forcing
`F` that is `O(s²)` in L² and uniformly bounded after two shifted Hodge
Laplacians. If the fourth-order shifted Hodge image of `P` is L²-continuous
from the left at `t` and the heat-evolved early values of `P` converge at `x`
to `k`, then `k` and `P t x` differ by `O(A * t)` in the fibre metric at `x`,
with a constant independent of `x`, `t`, `A`, `P` and `F`. -/
theorem exists_oneFormHeat_column_remainder_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (P F : ℝ → DifferentialForm I M 1)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => smoothFormToAlternatingL2 g 1 (P r))
        (smoothFormToAlternatingL2 g 1 (F s) -
          smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o (P s))) s) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 1 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2)
          (F s))‖ ≤ A) →
      ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 1
        (((metricHodgeLaplacianOneForm g o +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1)) ^ 2)
          (P s))) (Set.Iic t) t →
      ∀ (x : M) (k : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ),
      Filter.Tendsto (fun ε => if h : 0 < t - ε then
          smoothOneFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 1 (P ε)) x
          else 0) (𝓝[>] 0) (𝓝 k) →
      (oneFormMetricData g x).inner (k - P t x) (k - P t x) ≤ (C * A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hearly⟩ := exists_uniform_oneFormHeat_smallTime_fiberNormSq_bound g o
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_oneFormHeat_smoothInput_fiberNormSq_bound g o
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁,
    fun A hA P F t ht ht1 hP hF hLF hterm x k hinit => ?_⟩
  have hend := tendsto_oneFormHeat_terminal g o P t hterm x
  have hΦ0 := (((oneFormMetricData g x).innerCLM (k - P t x)).continuous.tendsto k).comp hinit
  have hΦ1 := (((oneFormMetricData g x).innerCLM (k - P t x)).continuous.tendsto
    (P t x)).comp hend
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt
      (fun r => (oneFormMetricData g x).inner (k - P t x) (if h : 0 < t - r then
        smoothOneFormHeatSemigroup g o (t - r) h (smoothFormToAlternatingL2 g 1 (P r)) x
        else 0))
      ((oneFormMetricData g x).inner (k - P t x) (if h : 0 < t - s then
        smoothOneFormHeatSemigroup g o (t - s) h (smoothFormToAlternatingL2 g 1 (F s)) x
        else 0)) s := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact hasDerivAt_oneFormHeat_pairing g o P (smoothFormToAlternatingL2 g 1 (F s))
      (sub_pos.mpr hs.2) (hP s hs) x (k - P t x)
  have hbound : ∀ s ∈ Set.Ioo 0 t,
      |(oneFormMetricData g x).inner (k - P t x) (if h : 0 < t - s then
        smoothOneFormHeatSemigroup g o (t - s) h (smoothFormToAlternatingL2 g 1 (F s)) x
        else 0)| ≤
      Real.sqrt ((oneFormMetricData g x).inner (k - P t x) (k - P t x)) *
        ((C₀ + C₁) * A) := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact metric_abs_inner_le (oneFormMetricData g x) _ _ (Real.sqrt_nonneg _)
      (mul_nonneg (add_nonneg hC₀ hC₁) hA)
      (Real.sq_sqrt ((oneFormMetricData g x).inner_nonneg _)).ge
      (forcing_bound g o hC₀ hC₁ hearly hlate hA (F s) hs.1 hs.2 ht1 (hF s hs) (hLF s hs) x)
  have hmain := abs_sub_le_of_deriv_bound hderiv hbound ht hΦ0 hΦ1
  have hq : (oneFormMetricData g x).innerCLM (k - P t x) (P t x) -
      (oneFormMetricData g x).innerCLM (k - P t x) k =
        -(oneFormMetricData g x).inner (k - P t x) (k - P t x) := by
    rw [MetricFiberData.innerCLM_apply, MetricFiberData.innerCLM_apply]
    simp only [MetricFiberData.inner, map_sub, LinearMap.sub_apply]
    ring
  rw [hq, abs_neg, abs_of_nonneg ((oneFormMetricData g x).inner_nonneg _)] at hmain
  apply le_sq_of_le_sqrt_mul ((oneFormMetricData g x).inner_nonneg _)
    (mul_nonneg (mul_nonneg (add_nonneg hC₀ hC₁) hA) ht.le)
  calc
    _ ≤ _ := hmain
    _ = _ := by ring

end IndexTheory

-- ported from TwoFormHeatShiftedInitialLimit

/-! # The time-shifted initial limit of an approximate heat-kernel column

For a fixed output point `x` and a fixed positive time `t`, the actual two-form
heat kernel `K(τ, x, y)` is continuous in the time `τ` at `t`, uniformly in the
input point `y` and in the input covector measured by the fibre metric at `y`.
The proof splits `K(τ, x, y) = Eval(t/4, x) ∘ H(τ - t/2) ∘ Eval(t/4, y)*`, uses
the uniform bound for heat evaluation, self-adjointness and strong continuity of
the L² heat semigroup at the positive time `t/2`, and a finite basis of the
output fibre.

Integrating against a smooth two-form gives an L¹-to-pointwise time continuity
of the heat flow. The main theorem applies this to a family `P ε` of smooth
approximate columns with an eventual uniform L¹ bound: the static weak limit
against the kernel at time `t` upgrades to the limit of the heat flow of `P ε`
at any times tending to `t`, in particular at the moving time `t - ε`.
-/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace IndexTheory
open Analysis

private theorem shifted_abs_inner_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V) :
    |D.inner v w| ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner w w) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_linearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : Real.sqrt (D.inner u u) = ‖e u‖ := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hn, hn, ← he, MetricFiberData.ofInnerProductSpace_inner]
  exact abs_real_inner_le_norm _ _

private theorem shifted_norm_le_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (u : V) :
    ‖u‖ ≤ ∑ i, |D.inner (D.flat.symm ((Module.finBasis ℝ V).coord i)) u| *
      ‖Module.finBasis ℝ V i‖ := by
  let b := Module.finBasis ℝ V
  have he : u = ∑ i, D.inner (D.flat.symm (b.coord i)) u • b i := by
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr u).symm
  calc
    ‖u‖ = ‖∑ i, D.inner (D.flat.symm (b.coord i)) u • b i‖ := congrArg norm he
    _ ≤ ∑ i, ‖D.inner (D.flat.symm (b.coord i)) u • b i‖ := norm_sum_le _ _
    _ = ∑ i, |D.inner (D.flat.symm (b.coord i)) u| * ‖b i‖ := by
      simp only [norm_smul, Real.norm_eq_abs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem shifted_fiber_inner (x : M)
    (v w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner v w = 1 * metricExteriorInnerAt g x v w := by
  rw [oneFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem shifted_continuous_fiberNorm (α : DifferentialForm I M 1) :
    Continuous (fun y => Real.sqrt ((oneFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [shifted_fiber_inner]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] in
private theorem shifted_integrable_fiberNorm (α : DifferentialForm I M 1) :
    Integrable (fun y => Real.sqrt ((oneFormMetricData g y).inner (α y) (α y)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (shifted_continuous_fiberNorm g α).continuousOn.integrableOn_compact
    isCompact_univ

private theorem shifted_evaluationAdjoint_norm_le (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ),
      ‖oneFormHeatEvaluationAdjoint g o a ha y v‖ ≤
        C * Real.sqrt ((oneFormMetricData g y).inner v v) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_oneFormHeat_evaluation_bound g o a ha
  refine ⟨Real.sqrt 2 * C, by positivity, fun y v => ?_⟩
  let f := oneFormHeatEvaluationAdjoint g o a ha y v
  let D := oneFormMetricData g y
  have hinner : ‖f‖ ^ 2 = D.inner v (oneFormHeatEvaluation g o a ha y f) := by
    rw [← real_inner_self_eq_norm_sq]
    exact oneFormHeatEvaluationAdjoint_inner g o a ha y v f
  have hcs := shifted_abs_inner_le D v (oneFormHeatEvaluation g o a ha y f)
  have hE : Real.sqrt (D.inner (oneFormHeatEvaluation g o a ha y f)
      (oneFormHeatEvaluation g o a ha y f)) ≤ Real.sqrt 2 * C * ‖f‖ := by
    have h := hbound f y
    have h2 : D.inner (oneFormHeatEvaluation g o a ha y f)
        (oneFormHeatEvaluation g o a ha y f) ≤ (Real.sqrt 2 * C * ‖f‖) ^ 2 := by
      rw [shifted_fiber_inner, oneFormHeatEvaluation_apply, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg ‖f‖)]
    exact (Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq (by positivity)).le
  have hsq : ‖f‖ * ‖f‖ ≤ (Real.sqrt 2 * C * Real.sqrt (D.inner v v)) * ‖f‖ := by
    calc
      ‖f‖ * ‖f‖ = D.inner v (oneFormHeatEvaluation g o a ha y f) := by rw [← hinner, sq]
      _ ≤ |D.inner v (oneFormHeatEvaluation g o a ha y f)| := le_abs_self _
      _ ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner (oneFormHeatEvaluation g o a ha y f)
          (oneFormHeatEvaluation g o a ha y f)) := hcs
      _ ≤ Real.sqrt (D.inner v v) * (Real.sqrt 2 * C * ‖f‖) :=
        mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
      _ = _ := by ring
  by_cases h0 : ‖f‖ = 0
  · change ‖f‖ ≤ Real.sqrt 2 * C * Real.sqrt (D.inner v v)
    rw [h0]
    positivity
  · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private theorem shifted_kernel_pair (a c τ : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hτ : 0 < τ)
    (h : τ = a + c + a) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner w (oneFormHeatKernel g o τ hτ x y v) =
      ⟪oneFormHeatEvaluationAdjoint g o a ha x w,
        oneFormHeatSemigroup g o c (oneFormHeatEvaluationAdjoint g o a ha y v)⟫_ℝ := by
  subst h
  rw [oneFormHeatKernel_add g o (a + c) a (by linarith) ha x y,
    oneFormHeatEvaluationAdjoint_inner]
  exact congrArg (fun β : DifferentialForm I M 1 => (oneFormMetricData g x).inner w (β x))
    (smoothOneFormHeatSemigroup_apply_add g o a c ha hc
      (oneFormHeatEvaluationAdjoint g o a ha y v))

private theorem shifted_kernel_sub_pair (a c₁ c₂ τ₁ τ₂ : ℝ) (ha : 0 < a)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (h₁ : τ₁ = a + c₁ + a) (h₂ : τ₂ = a + c₂ + a) (x y : M)
    (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner w
        (oneFormHeatKernel g o τ₁ hτ₁ x y v - oneFormHeatKernel g o τ₂ hτ₂ x y v) =
      ⟪oneFormHeatSemigroup g o c₁ (oneFormHeatEvaluationAdjoint g o a ha x w) -
          oneFormHeatSemigroup g o c₂ (oneFormHeatEvaluationAdjoint g o a ha x w),
        oneFormHeatEvaluationAdjoint g o a ha y v⟫_ℝ := by
  have hs₁ : ⟪oneFormHeatSemigroup g o c₁ (oneFormHeatEvaluationAdjoint g o a ha x w),
      oneFormHeatEvaluationAdjoint g o a ha y v⟫_ℝ =
      ⟪oneFormHeatEvaluationAdjoint g o a ha x w,
        oneFormHeatSemigroup g o c₁ (oneFormHeatEvaluationAdjoint g o a ha y v)⟫_ℝ :=
    (oneFormHeatSemigroup_isSelfAdjoint g o hc₁).isSymmetric _ _
  have hs₂ : ⟪oneFormHeatSemigroup g o c₂ (oneFormHeatEvaluationAdjoint g o a ha x w),
      oneFormHeatEvaluationAdjoint g o a ha y v⟫_ℝ =
      ⟪oneFormHeatEvaluationAdjoint g o a ha x w,
        oneFormHeatSemigroup g o c₂ (oneFormHeatEvaluationAdjoint g o a ha y v)⟫_ℝ :=
    (oneFormHeatSemigroup_isSelfAdjoint g o hc₂).isSymmetric _ _
  have hsub : (oneFormMetricData g x).inner w
      (oneFormHeatKernel g o τ₁ hτ₁ x y v - oneFormHeatKernel g o τ₂ hτ₂ x y v) =
      (oneFormMetricData g x).inner w (oneFormHeatKernel g o τ₁ hτ₁ x y v) -
        (oneFormMetricData g x).inner w (oneFormHeatKernel g o τ₂ hτ₂ x y v) :=
    map_sub ((oneFormMetricData g x).flat w) _ _
  rw [hsub, shifted_kernel_pair g o a c₁ τ₁ ha hc₁ hτ₁ h₁,
    shifted_kernel_pair g o a c₂ τ₂ ha hc₂ hτ₂ h₂, inner_sub_left, hs₁, hs₂]

private theorem shifted_pair_modulus (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ →
        ∀ (y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ),
          |(oneFormMetricData g x).inner w
            (oneFormHeatKernel g o τ hτ x y v - oneFormHeatKernel g o t ht x y v)| ≤
            η τ * Real.sqrt ((oneFormMetricData g y).inner v v) := by
  have ha : 0 < t / 4 := by positivity
  obtain ⟨C, hC, hadj⟩ := shifted_evaluationAdjoint_norm_le g o (t / 4) ha
  let φ := oneFormHeatEvaluationAdjoint g o (t / 4) ha x w
  refine ⟨fun τ => ‖oneFormHeatSemigroup g o (τ - t / 2) φ -
      oneFormHeatSemigroup g o (t / 2) φ‖ * C,
    fun τ => mul_nonneg (norm_nonneg _) hC, ?_, ?_⟩
  · have hc : ContinuousAt (fun s : ℝ => oneFormHeatSemigroup g o s φ) (t / 2) :=
      ((oneFormHeatSemigroup g o).continuousOn_apply φ).continuousAt
        (Ici_mem_nhds (by positivity))
    have hshift : Filter.Tendsto (fun τ : ℝ => τ - t / 2) (nhds t) (nhds (t / 2)) := by
      have h : Filter.Tendsto (fun τ : ℝ => τ - t / 2) (nhds t) (nhds (t - t / 2)) :=
        (continuous_sub_right (t / 2)).tendsto t
      have he : t - t / 2 = t / 2 := by ring
      rwa [he] at h
    have h1 : Filter.Tendsto (fun τ : ℝ => oneFormHeatSemigroup g o (τ - t / 2) φ)
        (nhds t) (nhds (oneFormHeatSemigroup g o (t / 2) φ)) := hc.tendsto.comp hshift
    have h2 := ((h1.sub_const (oneFormHeatSemigroup g o (t / 2) φ)).norm).mul_const C
    simpa only [sub_self, norm_zero, zero_mul] using h2
  · intro τ hτ hlt y v
    have h₁ : τ = t / 4 + (τ - t / 2) + t / 4 := by ring
    have h₂ : t = t / 4 + t / 2 + t / 4 := by ring
    rw [shifted_kernel_sub_pair g o (t / 4) (τ - t / 2) (t / 2) τ t ha (by linarith)
      (by positivity) hτ ht h₁ h₂ x y v w, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hadj y v) (norm_nonneg _))

private theorem shifted_norm_modulus (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ →
        ∀ (y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ),
          ‖oneFormHeatKernel g o τ hτ x y v - oneFormHeatKernel g o t ht x y v‖ ≤
            η τ * Real.sqrt ((oneFormMetricData g y).inner v v) := by
  let D := oneFormMetricData g x
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
  choose η hη0 hηt hηb using fun i => shifted_pair_modulus g o t ht x (D.flat.symm (b.coord i))
  refine ⟨fun τ => ∑ i, η i τ * ‖b i‖,
    fun τ => Finset.sum_nonneg (fun i _ => mul_nonneg (hη0 i τ) (norm_nonneg _)), ?_, ?_⟩
  · have h := tendsto_finsetSum Finset.univ (fun i _ => (hηt i).mul_const ‖b i‖)
    simpa only [zero_mul, Finset.sum_const_zero] using h
  · intro τ hτ hlt y v
    calc
      ‖oneFormHeatKernel g o τ hτ x y v - oneFormHeatKernel g o t ht x y v‖ ≤
          ∑ i, |D.inner (D.flat.symm (b.coord i))
            (oneFormHeatKernel g o τ hτ x y v - oneFormHeatKernel g o t ht x y v)| * ‖b i‖ :=
        shifted_norm_le_sum D _
      _ ≤ ∑ i, (η i τ * Real.sqrt ((oneFormMetricData g y).inner v v)) * ‖b i‖ :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hηb i τ hτ hlt y v) (norm_nonneg _))
      _ = (∑ i, η i τ * ‖b i‖) * Real.sqrt ((oneFormMetricData g y).inner v v) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem shifted_L1_modulus (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ → ∀ α : DifferentialForm I M 1,
        ‖smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 α) x -
          smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α) x‖ ≤
          η τ * ∫ y, Real.sqrt ((oneFormMetricData g y).inner (α y) (α y))
            ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  obtain ⟨η, hη0, hηt, hηb⟩ := shifted_norm_modulus g o t ht x
  refine ⟨η, hη0, hηt, fun τ hτ hlt α => ?_⟩
  have h₁ := integrable_oneFormHeatKernel_apply g o τ hτ x α
  have h₂ := integrable_oneFormHeatKernel_apply g o t ht x α
  have hn := shifted_integrable_fiberNorm g α
  rw [← oneFormHeatKernel_integral g o τ hτ x α, ← oneFormHeatKernel_integral g o t ht x α,
    ← integral_sub h₁ h₂]
  calc
    ‖∫ y, (oneFormHeatKernel g o τ hτ x y (α y) - oneFormHeatKernel g o t ht x y (α y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g‖ ≤
        ∫ y, ‖oneFormHeatKernel g o τ hτ x y (α y) - oneFormHeatKernel g o t ht x y (α y)‖
          ∂riemannianVolumeMeasure (I := I) (M := M) g := norm_integral_le_integral_norm _
    _ ≤ ∫ y, η τ * Real.sqrt ((oneFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_mono (h₁.sub h₂).norm (hn.const_mul _) (fun y => hηb τ hτ hlt y (α y))
    _ = η τ * ∫ y, Real.sqrt ((oneFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _

/-- For a fixed output point and output covector, the pairing of the actual
heat kernel is continuous in time at every positive time, uniformly in the
input point and in the input covector measured by the fibre metric there. -/
theorem eventually_oneFormHeatKernel_pairing_sub_le (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ),
      |(oneFormMetricData g x).inner w
        (oneFormHeatKernel g o τ hτ x y v - oneFormHeatKernel g o t ht x y v)| ≤
        δ * Real.sqrt ((oneFormMetricData g y).inner v v) := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_pair_modulus g o t ht x w
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ y v
  exact (hηb τ hτ hlt y v).trans (mul_le_mul_of_nonneg_right hη.le (Real.sqrt_nonneg _))

/-- For a fixed output point, the actual heat kernel is continuous in time at
every positive time in the norm of the output fibre, uniformly in the input
point and in the input covector measured by the fibre metric there. -/
theorem eventually_oneFormHeatKernel_sub_norm_le (t : ℝ) (ht : 0 < t) (x : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (y : M) (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ),
      ‖oneFormHeatKernel g o τ hτ x y v - oneFormHeatKernel g o t ht x y v‖ ≤
        δ * Real.sqrt ((oneFormMetricData g y).inner v v) := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_norm_modulus g o t ht x
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ y v
  exact (hηb τ hτ hlt y v).trans (mul_le_mul_of_nonneg_right hη.le (Real.sqrt_nonneg _))

/-- At a fixed output point, the heat flow of smooth two-forms is continuous in
time at every positive time, uniformly over inputs of bounded L¹ norm for the
fibre metric. -/
theorem eventually_oneFormHeat_sub_norm_le_integral (t : ℝ) (ht : 0 < t) (x : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (α : DifferentialForm I M 1),
      ‖smoothOneFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 1 α) x -
        smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 α) x‖ ≤
        δ * ∫ y, Real.sqrt ((oneFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_L1_modulus g o t ht x
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ α
  exact (hηb τ hτ hlt α).trans (mul_le_mul_of_nonneg_right hη.le
    (integral_nonneg (fun y => Real.sqrt_nonneg _)))

/-- Moving-time form of the initial limit. Let smooth two-forms `P i` converge
weakly against the fixed positive-time kernel row at `x`, with an eventual
uniform L¹ bound for the fibre metric. Then their heat flow at any times `s i`
tending to `t` has the same limit at `x`. -/
theorem tendsto_oneFormHeat_moving_time {ι : Type*} {l : Filter ι}
    (P : ι → DifferentialForm I M 1) (s : ι → ℝ) (t : ℝ) (ht : 0 < t) (x : M)
    (c : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (hs : Filter.Tendsto s l (nhds t))
    (hweak : Filter.Tendsto (fun i => ∫ y, oneFormHeatKernel g o t ht x y (P i y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) l (nhds c))
    (hL1 : ∃ B : ℝ, ∀ᶠ i in l,
      ∫ y, Real.sqrt ((oneFormMetricData g y).inner (P i y) (P i y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) :
    Filter.Tendsto (fun i => if h : 0 < s i then
        smoothOneFormHeatSemigroup g o (s i) h (smoothFormToAlternatingL2 g 1 (P i)) x
        else 0) l (nhds c) := by
  obtain ⟨η, hη0, hηt, hηb⟩ := shifted_L1_modulus g o t ht x
  obtain ⟨B, hB⟩ := hL1
  have hstatic : Filter.Tendsto
      (fun i => smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 (P i)) x)
      l (nhds c) :=
    Filter.Tendsto.congr (fun i => oneFormHeatKernel_integral g o t ht x (P i)) hweak
  have hbound : Filter.Tendsto (fun i => η (s i) * B) l (nhds 0) := by
    have h : Filter.Tendsto (fun i => η (s i)) l (nhds 0) := hηt.comp hs
    simpa only [zero_mul] using h.mul_const B
  have hdiff : Filter.Tendsto (fun i => (if h : 0 < s i then
        smoothOneFormHeatSemigroup g o (s i) h (smoothFormToAlternatingL2 g 1 (P i)) x
        else 0) -
        smoothOneFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 1 (P i)) x)
      l (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hs.eventually (lt_mem_nhds (show t / 2 < t by linarith)), hB]
      with i hi hBi
    have h0 : 0 < s i := by linarith
    rw [dite_eq_left h0]
    exact (hηb (s i) h0 hi (P i)).trans (mul_le_mul_of_nonneg_left hBi (hη0 _))
  have h := hdiff.add hstatic
  simpa only [sub_add_cancel, zero_add] using h

/-- The time-shifted initial limit. If smooth approximate columns `P ε` converge
weakly against the fixed positive-time kernel row at `x` and have an eventual
uniform L¹ bound for the fibre metric, then their heat flow at the moving time
`t - ε` has the same limit at `x`. -/
theorem tendsto_oneFormHeat_shifted_column
    (P : ℝ → DifferentialForm I M 1) (p : M) (a : TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ)
    (t : ℝ) (ht : 0 < t) (x : M)
    (hweak : Filter.Tendsto (fun ε => ∫ y, oneFormHeatKernel g o t ht x y (P ε y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (oneFormHeatKernel g o t ht x p a)))
    (hL1 : ∃ B : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∫ y, Real.sqrt ((oneFormMetricData g y).inner (P ε y) (P ε y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) :
    Filter.Tendsto (fun ε => if h : 0 < t - ε then
        smoothOneFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 1 (P ε)) x
        else 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (oneFormHeatKernel g o t ht x p a)) := by
  have hshift : Filter.Tendsto (fun ε : ℝ => t - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds t) := by
    have h : Filter.Tendsto (fun ε : ℝ => t - ε) (nhds 0) (nhds (t - 0)) :=
      (continuous_sub_left t).tendsto 0
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact tendsto_oneFormHeat_moving_time g o P (fun ε => t - ε) t ht x
    (oneFormHeatKernel g o t ht x p a) hshift hweak hL1

end IndexTheory
