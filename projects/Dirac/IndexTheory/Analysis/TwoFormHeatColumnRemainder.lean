import IndexTheory.Analysis.TwoFormHeatDuhamelBounds
import IndexTheory.Analysis.TwoFormHeatKernel
import IndexTheory.Analysis.TwoFormHeatInitialJetConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus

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

namespace IndexTheory.Analysis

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
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      (twoFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    twoFormMetricData_inner, heval]
  rfl

/-- The actual L² Hodge operator is symmetric on its domain. -/
theorem hodgeLaplacianTwoFormL2_isFormalAdjoint :
    (hodgeLaplacianTwoFormL2 g).IsFormalAdjoint (hodgeLaplacianTwoFormL2 g) := by
  have hA := hodgeLaplacianTwoFormL2_isSelfAdjoint g
  have h := LinearPMap.adjoint_isFormalAdjoint (hodgeLaplacianTwoFormL2_dense_domain g)
  change (hodgeLaplacianTwoFormL2 g).adjoint = hodgeLaplacianTwoFormL2 g at hA
  rwa [hA] at h

/-- The evaluation adjoint at a later time is the heat flow of the evaluation
adjoint at an earlier positive time. -/
theorem twoFormHeatEvaluationAdjoint_eq_heatSemigroup (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatEvaluationAdjoint g o b hb x w =
      twoFormHeatSemigroup g o (b - a) (twoFormHeatEvaluationAdjoint g o a ha x w) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = a + r := ⟨b - a, by ring⟩
  have hr : 0 ≤ r := by linarith
  rw [add_sub_cancel_left]
  apply ext_inner_right ℝ
  intro f
  have hsym : ⟪twoFormHeatSemigroup g o r (twoFormHeatEvaluationAdjoint g o a ha x w), f⟫_ℝ =
      ⟪twoFormHeatEvaluationAdjoint g o a ha x w, twoFormHeatSemigroup g o r f⟫_ℝ :=
    (twoFormHeatSemigroup_isSelfAdjoint g o hr).isSymmetric _ _
  rw [hsym, twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluationAdjoint_inner,
    twoFormHeatEvaluation_apply, twoFormHeatEvaluation_apply,
    smoothTwoFormHeatSemigroup_apply_add g o a r ha hr f]

/-- The evaluation adjoint takes values in the domain of the L² Hodge operator. -/
theorem twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain (τ : ℝ) (hτ : 0 < τ)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatEvaluationAdjoint g o τ hτ x w ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [twoFormHeatEvaluationAdjoint_eq_heatSemigroup g o (τ / 2) τ (half_pos hτ) hτ
    (by linarith) x w]
  exact twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o (by linarith) _

/-- The evaluation adjoint solves the L² Hodge heat equation in its time variable. -/
theorem hasDerivAt_twoFormHeatEvaluationAdjoint (τ : ℝ) (hτ : 0 < τ)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun r => if hr : 0 < r then twoFormHeatEvaluationAdjoint g o r hr x w else 0)
      (-hodgeLaplacianTwoFormL2 g ⟨twoFormHeatEvaluationAdjoint g o τ hτ x w,
        twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain g o τ hτ x w⟩) τ := by
  have ha : 0 < τ / 2 := half_pos hτ
  have hat : τ / 2 < τ := half_lt_self hτ
  have hd := (twoFormHeatSemigroup_hasDerivAt g o (sub_pos.mpr hat)
    (twoFormHeatEvaluationAdjoint g o (τ / 2) ha x w)).comp_sub_const τ (τ / 2)
  have he : (fun r => if hr : 0 < r then twoFormHeatEvaluationAdjoint g o r hr x w else 0)
      =ᶠ[𝓝 τ] fun r => twoFormHeatSemigroup g o (r - τ / 2)
        (twoFormHeatEvaluationAdjoint g o (τ / 2) ha x w) := by
    filter_upwards [eventually_gt_nhds hat] with r hr
    rw [dite_eq_left (ha.trans hr)]
    exact twoFormHeatEvaluationAdjoint_eq_heatSemigroup g o (τ / 2) r ha (ha.trans hr) hr.le x w
  have hval : twoFormHeatSemigroup g o (τ - τ / 2)
      (twoFormHeatEvaluationAdjoint g o (τ / 2) ha x w) =
        twoFormHeatEvaluationAdjoint g o τ hτ x w :=
    (twoFormHeatEvaluationAdjoint_eq_heatSemigroup g o (τ / 2) τ ha hτ hat.le x w).symm
  have hderiv : -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatSemigroup g o (τ - τ / 2)
        (twoFormHeatEvaluationAdjoint g o (τ / 2) ha x w),
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o (sub_pos.mpr hat) _⟩ =
      -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatEvaluationAdjoint g o τ hτ x w,
        twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain g o τ hτ x w⟩ :=
    congrArg (fun u => -hodgeLaplacianTwoFormL2 g u) (Subtype.ext hval)
  rw [← hderiv]
  exact hd.congr_of_eventuallyEq he

/-- Pairing a strong solution of the forced Hodge heat equation with the
backward heat evolution at a point differentiates to the heat-evolved forcing
alone: the two Hodge terms cancel by symmetry. -/
theorem hasDerivAt_twoFormHeat_pairing (P : ℝ → DifferentialForm I M 2)
    (R : (tensorL2AlternatingProjection g 2).range) {t s : ℝ} (hs : 0 < t - s)
    (hP : HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
      (R - smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (P s))) s)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun r => (twoFormMetricData g x).inner w (if h : 0 < t - r then
        smoothTwoFormHeatSemigroup g o (t - r) h (smoothFormToAlternatingL2 g 2 (P r)) x
        else 0))
      ((twoFormMetricData g x).inner w (smoothTwoFormHeatSemigroup g o (t - s) hs R x)) s := by
  have hadj := (hasDerivAt_twoFormHeatEvaluationAdjoint g o (t - s) hs x w).comp_const_sub t s
  have hin := hadj.inner ℝ hP
  have hfun : (fun r => (twoFormMetricData g x).inner w (if h : 0 < t - r then
        smoothTwoFormHeatSemigroup g o (t - r) h (smoothFormToAlternatingL2 g 2 (P r)) x
        else 0)) = fun r =>
      ⟪(if h : 0 < t - r then twoFormHeatEvaluationAdjoint g o (t - r) h x w else 0),
        smoothFormToAlternatingL2 g 2 (P r)⟫_ℝ := by
    funext r
    by_cases h : 0 < t - r
    · rw [dite_eq_left h, dite_eq_left h, twoFormHeatEvaluationAdjoint_inner,
        twoFormHeatEvaluation_apply]
    · rw [dite_eq_right h, dite_eq_right h, inner_zero_left]
      simp only [MetricFiberData.inner, map_zero]
  have hval : ⟪(if h : 0 < t - s then twoFormHeatEvaluationAdjoint g o (t - s) h x w else 0),
        R - smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (P s))⟫_ℝ +
      ⟪- -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatEvaluationAdjoint g o (t - s) hs x w,
        twoFormHeatEvaluationAdjoint_mem_hodgeLaplacianTwoFormL2_domain g o (t - s) hs x w⟩,
        smoothFormToAlternatingL2 g 2 (P s)⟫_ℝ =
      (twoFormMetricData g x).inner w (smoothTwoFormHeatSemigroup g o (t - s) hs R x) := by
    rw [dite_eq_left hs, inner_formalAdjoint_cancel (hodgeLaplacianTwoFormL2 g)
      (hodgeLaplacianTwoFormL2_isFormalAdjoint g) _ _ R _ _
      (smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o (P s))
      (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o (P s)),
      twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluation_apply]
  rw [hfun, ← hval]
  exact hin

private theorem forcing_bound {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hearly : ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
        riemannianFiberNormSq g 0 2 x
          ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)).toSection x) ≤
            (C₀ / t ^ 2) ^ 2 * ‖f‖ ^ 2)
    (hlate : ∀ (t : ℝ) (ht : 0 < t) (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht
          (smoothFormToAlternatingL2 g 2 α))).toSection x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacianTwoForm g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ^ 2)
    {A : ℝ} (hA : 0 ≤ A) (α : DifferentialForm I M 2) {t s : ℝ} (hs0 : 0 < s) (hst : s < t)
    (ht1 : t ≤ 1) (hF : ‖smoothFormToAlternatingL2 g 2 α‖ ≤ A * s ^ 2)
    (hLF : ‖smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacianTwoForm g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ≤ A)
    (x : M) :
    (twoFormMetricData g x).inner
      (smoothTwoFormHeatSemigroup g o (t - s) (sub_pos.mpr hst)
        (smoothFormToAlternatingL2 g 2 α) x)
      (smoothTwoFormHeatSemigroup g o (t - s) (sub_pos.mpr hst)
        (smoothFormToAlternatingL2 g 2 α) x) ≤ ((C₀ + C₁) * A) ^ 2 := by
  have hr : 0 < t - s := sub_pos.mpr hst
  rw [← tensor_fiber_form]
  have hr1 : t - s ≤ 1 := by linarith
  by_cases hsmall : s ≤ t - s
  · have hbase := hearly (t - s) hr hr1 (smoothFormToAlternatingL2 g 2 α) x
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
    (hlate : ∀ (t : ℝ) (ht : 0 < t) (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht
          (smoothFormToAlternatingL2 g 2 α))).toSection x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacianTwoForm g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ^ 2)
    (α β : DifferentialForm I M 2) (τ : ℝ) (hτ : 0 < τ) (x : M) :
    (twoFormMetricData g x).inner
        (smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 α) x - β x)
        (smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 α) x - β x) ≤
      2 * (C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacianTwoForm g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) -
        smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacianTwoForm g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) β)‖ ^ 2) +
        2 * riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g
          (smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 β) -
            β)).toSection x) := by
  have hsplit : smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 α) x - β x =
      (smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 (α - β))) x +
        (smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 β) - β) x := by
    rw [map_sub, map_sub, DifferentialForm.sub_apply, DifferentialForm.sub_apply]
    module
  have hnorm : smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacianTwoForm g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) (α - β)) =
      smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α) -
      smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) β) := by
    rw [map_sub, map_sub]
  have h := hlate τ hτ (α - β) x
  rw [hnorm] at h
  rw [hsplit]
  refine (metric_inner_add_le (twoFormMetricData g x) _ _).trans ?_
  rw [← tensor_fiber_form g, ← tensor_fiber_form g]
  linarith

/-- If the fourth-order shifted Hodge image of a smooth family is L²-continuous
from the left at time `t`, then its backward heat evolution converges at every
point to the terminal value. -/
theorem tendsto_twoFormHeat_terminal (P : ℝ → DifferentialForm I M 2) (t : ℝ)
    (hterm : ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacianTwoForm g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) (P s)))
      (Set.Iic t) t) (x : M) :
    Filter.Tendsto (fun s => if h : 0 < t - s then
        smoothTwoFormHeatSemigroup g o (t - s) h (smoothFormToAlternatingL2 g 2 (P s)) x
        else 0) (𝓝[<] t) (𝓝 (P t x)) := by
  obtain ⟨C₁, -, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound g o
  apply tendsto_of_metric_inner_tendsto_zero (twoFormMetricData g x)
  have h1 := ((((hterm.mono Set.Iio_subset_Iic_self).tendsto.sub_const
    (smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacianTwoForm g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
        (P t)))).norm.pow 2).const_mul (C₁ ^ 2)).const_mul 2
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero] at h1
  have hshift : Filter.Tendsto (fun s => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (tendsto_const_nhds (x := t) (f := 𝓝 t)).sub (Filter.tendsto_id (x := 𝓝 t))
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hs))
  have h2 := (((tendstoUniformly_twoFormHeat_covariantDerivative_zero g o 0
    (P t)).tendsto_at x).comp hshift).const_mul 2
  rw [mul_zero] at h2
  have h2' : Filter.Tendsto (fun s => 2 * (if hτ : 0 < t - s then
      riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g
        (smoothTwoFormHeatSemigroup g o (t - s) hτ (smoothFormToAlternatingL2 g 2 (P t)) -
          P t)).toSection x) else 0)) (𝓝[<] t) (𝓝 0) := h2
  have hsum := h1.add h2'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun s => (twoFormMetricData g x).inner_nonneg _) ?_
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
theorem exists_twoFormHeat_column_remainder_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (P F : ℝ → DifferentialForm I M 2)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
        (smoothFormToAlternatingL2 g 2 (F s) -
          smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (P s))) s) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (F s))‖ ≤ A) →
      ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (P s))) (Set.Iic t) t →
      ∀ (x : M) (k : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      Filter.Tendsto (fun ε => if h : 0 < t - ε then
          smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
          else 0) (𝓝[>] 0) (𝓝 k) →
      (twoFormMetricData g x).inner (k - P t x) (k - P t x) ≤ (C * A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hearly⟩ := exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound g o
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound g o
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁,
    fun A hA P F t ht ht1 hP hF hLF hterm x k hinit => ?_⟩
  have hend := tendsto_twoFormHeat_terminal g o P t hterm x
  have hΦ0 := (((twoFormMetricData g x).innerCLM (k - P t x)).continuous.tendsto k).comp hinit
  have hΦ1 := (((twoFormMetricData g x).innerCLM (k - P t x)).continuous.tendsto
    (P t x)).comp hend
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt
      (fun r => (twoFormMetricData g x).inner (k - P t x) (if h : 0 < t - r then
        smoothTwoFormHeatSemigroup g o (t - r) h (smoothFormToAlternatingL2 g 2 (P r)) x
        else 0))
      ((twoFormMetricData g x).inner (k - P t x) (if h : 0 < t - s then
        smoothTwoFormHeatSemigroup g o (t - s) h (smoothFormToAlternatingL2 g 2 (F s)) x
        else 0)) s := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact hasDerivAt_twoFormHeat_pairing g o P (smoothFormToAlternatingL2 g 2 (F s))
      (sub_pos.mpr hs.2) (hP s hs) x (k - P t x)
  have hbound : ∀ s ∈ Set.Ioo 0 t,
      |(twoFormMetricData g x).inner (k - P t x) (if h : 0 < t - s then
        smoothTwoFormHeatSemigroup g o (t - s) h (smoothFormToAlternatingL2 g 2 (F s)) x
        else 0)| ≤
      Real.sqrt ((twoFormMetricData g x).inner (k - P t x) (k - P t x)) *
        ((C₀ + C₁) * A) := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact metric_abs_inner_le (twoFormMetricData g x) _ _ (Real.sqrt_nonneg _)
      (mul_nonneg (add_nonneg hC₀ hC₁) hA)
      (Real.sq_sqrt ((twoFormMetricData g x).inner_nonneg _)).ge
      (forcing_bound g o hC₀ hC₁ hearly hlate hA (F s) hs.1 hs.2 ht1 (hF s hs) (hLF s hs) x)
  have hmain := abs_sub_le_of_deriv_bound hderiv hbound ht hΦ0 hΦ1
  have hq : (twoFormMetricData g x).innerCLM (k - P t x) (P t x) -
      (twoFormMetricData g x).innerCLM (k - P t x) k =
        -(twoFormMetricData g x).inner (k - P t x) (k - P t x) := by
    rw [MetricFiberData.innerCLM_apply, MetricFiberData.innerCLM_apply]
    simp only [MetricFiberData.inner, map_sub, LinearMap.sub_apply]
    ring
  rw [hq, abs_neg, abs_of_nonneg ((twoFormMetricData g x).inner_nonneg _)] at hmain
  apply le_sq_of_le_sqrt_mul ((twoFormMetricData g x).inner_nonneg _)
    (mul_nonneg (mul_nonneg (add_nonneg hC₀ hC₁) hA) ht.le)
  calc
    _ ≤ _ := hmain
    _ = _ := by ring

end IndexTheory.Analysis
