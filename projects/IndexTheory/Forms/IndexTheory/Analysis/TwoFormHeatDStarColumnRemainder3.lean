import IndexTheory.Analysis.TwoFormHeatColumnRemainder3
import IndexTheory.Geometry.OddSignatureHeatTraceIntegral3

/-!
# The first-derivative heat-column remainder for d⋆ in dimension three

The pointwise value of the two-form heat flow is controlled by `‖(Δ + c) α‖_{L²}` uniformly in
time and point, `d⋆` of the heat flow at a point is an `L²` pairing with a fixed smooth test
form, and the resulting remainder engine bounds `(d⋆ P_t)(x)` against `(d⋆ K_t(·, p) a)(x)` by
`C A t` under the same forcing hypotheses as the zeroth-order engine, with the weak initial limit
supplied by approximate point masses.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section DStarColumnRemainder
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Analysis

private theorem c1_abs_sub_le_of_deriv_bound {Φ Φ' : ℝ → ℝ} {t B a b : ℝ}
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

private theorem c1_le_sq_of_le_sqrt_mul {q K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K)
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

private theorem c1_metric_inner_add_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (a b : V) :
    D.inner (a + b) (a + b) ≤ 2 * D.inner a a + 2 * D.inner b b := by
  have h := D.inner_nonneg (a - b)
  have hs := D.inner_comm a b
  simp only [MetricFiberData.inner, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at h hs ⊢
  linarith

private theorem c1_metric_abs_inner_le {V : Type*} [NormedAddCommGroup V]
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

private theorem c1_tendsto_of_metric_inner_tendsto_zero {V : Type*} [NormedAddCommGroup V]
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

private theorem c1_tendsto_inner_self {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*}
    {l : Filter ι} (G : ι → V) (p : V) (h : Filter.Tendsto G l (𝓝 p)) :
    Filter.Tendsto (fun i => D.inner (G i - p) (G i - p)) l (𝓝 0) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : D.inner u u = ‖e u‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have h2 : Filter.Tendsto (fun i => e (G i - p)) l (𝓝 0) := by
    have h0 := (e.continuous.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr h)
    rw [map_zero] at h0
    exact h0
  have h3 : Filter.Tendsto (fun i => ‖e (G i - p)‖ ^ 2) l (𝓝 0) := by
    have h4 := h2.norm.pow 2
    rwa [norm_zero, zero_pow two_ne_zero] at h4
  exact h3.congr fun i => (hn _).symm

private theorem c1_inner_formalAdjoint_cancel {V : Type*} [NormedAddCommGroup V]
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

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem c1_tensor_fiber_form (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (x : M) :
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

/-- In dimension three, heat flow from a smooth two-form is bounded pointwise, uniformly in
positive time and in the point, by one shifted Hodge Laplacian of the initial form in L²
(the Sobolev embedding `H² ⊂ C⁰`). -/
theorem exists_uniform_twoFormHeat_smoothInput_fiberInner_bound_one3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (hτ : 0 < τ) (α : DifferentialForm I M 2) (x : M),
      (twoFormMetricData g x).inner
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x)
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x) ≤
        C ^ 2 * ‖smoothFormToAlternatingL2 g 2
          ((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) α)‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 2
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 2 2
  obtain ⟨C₂, hC₂, hheat⟩ := exists_twoFormHeatSemigroup_smoothInput_sobolev_bound3 g o 1
  refine ⟨C₀ * (C₁ * C₂), by positivity, fun τ hτ α x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat τ hτ.le α
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o τ hτ
    (smoothFormToAlternatingL2 g 2 α))
  have hrepr : ccTensorToHs g 2 2 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 2)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL23 g o τ hτ _)
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj := hjet S
  change (∑ j ∈ Finset.range 3, ‖iteratedCovGrad g 0 2 j S‖) ≤
    C₁ * ‖ccTensorToHs g 2 2 S‖ at hj
  rw [hrepr] at hj
  have hb' : ‖u‖ ≤ C₂ * ‖smoothFormToAlternatingL2 g 2
      ((metricHodgeLaplacian3Two g o +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) α)‖ := by
    simpa only [pow_one] using hbound
  have hsum : (∑ j ∈ Finset.range 3, ‖iteratedCovGrad g 0 2 j S‖ ^ 2) ≤
      (C₁ * ‖u‖) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  rw [← c1_tensor_fiber_form g]
  calc
    _ ≤ C₀ ^ 2 * (C₁ * ‖u‖) ^ 2 := hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * ‖smoothFormToAlternatingL2 g 2
          ((metricHodgeLaplacian3Two g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) α)‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hC₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hb' hC₁) 2) (sq_nonneg _)
    _ = _ := by ring

private theorem c1_time_congr (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o a ha f = smoothTwoFormHeatSemigroup3 g o b hb f := by
  subst h
  rfl

/-- Splitting smooth heat flow: `S_τ β = S_a (S_{τ-a} β)` as smooth forms. -/
private theorem c1_split (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hat : a < τ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o τ hτ f =
      smoothTwoFormHeatSemigroup3 g o a ha (smoothFormToAlternatingL2 g 2
        (smoothTwoFormHeatSemigroup3 g o (τ - a) (sub_pos.mpr hat) f)) := by
  rw [c1_time_congr g o hτ (by linarith : 0 < a + (τ - a)) (by ring) f,
    smoothTwoFormHeatSemigroup_apply_add3 g o a (τ - a) ha (sub_pos.mpr hat).le f,
    smoothTwoFormHeatSemigroup_toL23]

/-- **Pairing identity for `d⋆` of heat flow at a point.** For `τ > 2a > 0`,
`⟨w, (d⋆ S_τ f)(x)⟩ = ⟪S_{τ-2a} k, f⟫` for every alternating L² input `f`, with the fixed smooth test vector
`k = d⋆ S_a (adj_a(x) w)`. -/
theorem inner_dStar3_smoothTwoFormHeatSemigroup3_eq (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (h2a : 2 * a < τ) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f : (tensorL2AlternatingProjection g 2).range) :
    (twoFormMetricData g x).inner w
        (dStar3 g o (smoothTwoFormHeatSemigroup3 g o τ hτ (f)) x) =
      ⟪twoFormHeatSemigroup3 g o (τ - 2 * a) (smoothFormToAlternatingL2 g 2
          (dStar3 g o (smoothTwoFormHeatSemigroup3 g o a ha
            (twoFormHeatEvaluationAdjoint3 g o a ha x w)))),
        f⟫_ℝ := by
  have hat : a < τ := by linarith
  have hat2 : a < τ - a := by linarith
  let γ₂ := smoothTwoFormHeatSemigroup3 g o (τ - a - a) (by linarith)
    (f)
  let γ₁ := smoothTwoFormHeatSemigroup3 g o (τ - a) (sub_pos.mpr hat)
    (f)
  have hγ₁ : γ₁ = smoothTwoFormHeatSemigroup3 g o a ha (smoothFormToAlternatingL2 g 2 γ₂) :=
    c1_split g o ha (sub_pos.mpr hat) hat2 _
  have hsa := (twoFormHeatSemigroup_isSelfAdjoint3 g o ha.le).isSymmetric
  have hsb := (twoFormHeatSemigroup_isSelfAdjoint3 g o
    (by linarith : (0 : ℝ) ≤ τ - 2 * a)).isSymmetric
  calc
    (twoFormMetricData g x).inner w
        (dStar3 g o (smoothTwoFormHeatSemigroup3 g o τ hτ (f)) x)
        = (twoFormMetricData g x).inner w
            (twoFormHeatEvaluation3 g o a ha x (smoothFormToAlternatingL2 g 2 (dStar3 g o γ₁))) := by
      rw [c1_split g o ha hτ hat, dStar3_smoothTwoFormHeatSemigroup3, twoFormHeatEvaluation_apply3]
    _ = ⟪twoFormHeatEvaluationAdjoint3 g o a ha x w,
          smoothFormToAlternatingL2 g 2 (dStar3 g o γ₁)⟫_ℝ :=
      (twoFormHeatEvaluationAdjoint_inner3 g o a ha x w _).symm
    _ = ⟪twoFormHeatEvaluationAdjoint3 g o a ha x w,
          twoFormHeatSemigroup3 g o a (smoothFormToAlternatingL2 g 2 (dStar3 g o γ₂))⟫_ℝ := by
      rw [hγ₁, dStar3_smoothTwoFormHeatSemigroup3, smoothTwoFormHeatSemigroup_toL23]
    _ = ⟪twoFormHeatSemigroup3 g o a (twoFormHeatEvaluationAdjoint3 g o a ha x w),
          smoothFormToAlternatingL2 g 2 (dStar3 g o γ₂)⟫_ℝ := (hsa _ _).symm
    _ = ⟪smoothFormToAlternatingL2 g 2 (smoothTwoFormHeatSemigroup3 g o a ha
            (twoFormHeatEvaluationAdjoint3 g o a ha x w)),
          smoothFormToAlternatingL2 g 2 (dStar3 g o γ₂)⟫_ℝ := by
      rw [smoothTwoFormHeatSemigroup_toL23]
    _ = ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o (smoothTwoFormHeatSemigroup3 g o a ha
            (twoFormHeatEvaluationAdjoint3 g o a ha x w))), smoothFormToAlternatingL2 g 2 γ₂⟫_ℝ := by
      rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner,
        metricFormL2Inner_dStar3]
    _ = ⟪smoothFormToAlternatingL2 g 2 (dStar3 g o (smoothTwoFormHeatSemigroup3 g o a ha
            (twoFormHeatEvaluationAdjoint3 g o a ha x w))),
          twoFormHeatSemigroup3 g o (τ - 2 * a) (f)⟫_ℝ := by
      rw [smoothTwoFormHeatSemigroup_toL23, show τ - a - a = τ - 2 * a by ring]
    _ = _ := hsb _ _ |>.symm

/-- Pairing `w` with `d⋆` of the backward heat evolution of a strong solution of the forced
heat equation differentiates to the pairing with `d⋆` of the evolved forcing. -/
private theorem c1_hasDerivAt (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (P F : ℝ → DifferentialForm I M 2) {t s : ℝ} (hs : 0 < t - s)
    (hP : HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
      (smoothFormToAlternatingL2 g 2 (F s) -
        smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o (P s))) s)
    (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasDerivAt (fun r => (twoFormMetricData g x).inner w (if h : 0 < t - r then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - r) h
          (smoothFormToAlternatingL2 g 2 (P r))) x else 0))
      ((twoFormMetricData g x).inner w (dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - s) hs
        (smoothFormToAlternatingL2 g 2 (F s))) x)) s := by
  set a := (t - s) / 4 with ha_def
  have ha : 0 < a := by positivity
  let k := smoothFormToAlternatingL2 g 2
    (dStar3 g o (smoothTwoFormHeatSemigroup3 g o a ha
      (twoFormHeatEvaluationAdjoint3 g o a ha x w)))
  have hτ0 : 0 < (t - 2 * a) - s := by rw [ha_def]; linarith
  have hS := (twoFormHeatSemigroup_hasDerivAt3 g o hτ0 k).comp_const_sub (t - 2 * a) s
  have hin := hS.inner ℝ hP
  have hval : ⟪twoFormHeatSemigroup3 g o ((t - 2 * a) - s) k,
        smoothFormToAlternatingL2 g 2 (F s) -
          smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o (P s))⟫_ℝ +
      ⟪- -hodgeLaplacianTwoFormL2 g ⟨twoFormHeatSemigroup3 g o ((t - 2 * a) - s) k,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o hτ0 k⟩,
        smoothFormToAlternatingL2 g 2 (P s)⟫_ℝ =
      ⟪twoFormHeatSemigroup3 g o ((t - 2 * a) - s) k, smoothFormToAlternatingL2 g 2 (F s)⟫_ℝ :=
    c1_inner_formalAdjoint_cancel (hodgeLaplacianTwoFormL2 g)
      (hodgeLaplacianTwoFormL2_isFormalAdjoint3 g) _ _ _ _ _
      (smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o (P s))
      (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL23 g o (P s))
  rw [hval] at hin
  have htarget : (twoFormMetricData g x).inner w (dStar3 g o (smoothTwoFormHeatSemigroup3 g o
      (t - s) hs (smoothFormToAlternatingL2 g 2 (F s))) x) =
      ⟪twoFormHeatSemigroup3 g o ((t - 2 * a) - s) k, smoothFormToAlternatingL2 g 2 (F s)⟫_ℝ := by
    rw [inner_dStar3_smoothTwoFormHeatSemigroup3_eq g o ha hs (by rw [ha_def]; linarith) x w (smoothFormToAlternatingL2 g 2 (F s))]
    congr 3
    ring
  rw [htarget]
  apply hin.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show s < t - 2 * a by rw [ha_def]; linarith)] with r hr
  have hr0 : 0 < t - r := by linarith
  rw [dite_eq_left hr0, inner_dStar3_smoothTwoFormHeatSemigroup3_eq g o ha hr0 (by linarith) x w (smoothFormToAlternatingL2 g 2 (P r))]
  congr 3
  ring

/-- The shifted Hodge operator `Δ + c` on two-forms, `c = ‖K‖ + 1`. -/
private def c1Shift (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  metricHodgeLaplacian3Two g o + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
    (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)

omit [I.Boundaryless] in
private theorem c1_range_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (a b : (tensorL2AlternatingProjection g 2).range) : ⟪c • a, b⟫_ℝ = c * ⟪a, b⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left]

omit [I.Boundaryless] in
private theorem c1_range_smul_right (g : SmoothRiemannianMetric I M) (c : ℝ)
    (a b : (tensorL2AlternatingProjection g 2).range) : ⟪a, c • b⟫_ℝ = c * ⟪a, b⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]

private theorem c1_inner_L_symm (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α β : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 (c1Shift g o α), smoothFormToAlternatingL2 g 2 β⟫_ℝ =
      ⟪smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2 g 2 (c1Shift g o β)⟫_ℝ := by
  simp only [c1Shift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    map_smul, inner_add_left, inner_add_right, smoothFormToAlternatingL2_inner,
    metricHodgeLaplacian3Two_symmetric]
  rw [c1_range_smul_left, c1_range_smul_right]

private theorem c1_dStar_sq_le (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    ‖smoothFormToAlternatingL2 g 2 (dStar3 g o α)‖ ^ 2 ≤
      ⟪smoothFormToAlternatingL2 g 2 (c1Shift g o α), smoothFormToAlternatingL2 g 2 α⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, smoothFormToAlternatingL2_inner,
    smoothFormToAlternatingL2_inner]
  simp only [c1Shift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    metricFormL2Inner_add_left, metricFormL2Inner_smul_left]
  have h1 := metricFormL2Inner_dStar3_self_le g o α
  have h2 := metricFormL2Inner_self_nonneg g α
  have hc : 0 ≤ ‖alternatingL2TwoFormCurvaturePotential g‖ + 1 := by positivity
  norm_num [Nat.factorial]
  nlinarith

private theorem c1_dStar_shift (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    dStar3 g o (c1Shift g o α) = c1Shift g o (dStar3 g o α) := by
  simp only [c1Shift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    map_smul, metricHodgeLaplacian3Two_dStar3]

private theorem c1_shift_sq_le (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    ‖smoothFormToAlternatingL2 g 2 (c1Shift g o α)‖ ^ 2 ≤
      ‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) α)‖ *
        ‖smoothFormToAlternatingL2 g 2 α‖ := by
  rw [← real_inner_self_eq_norm_sq, c1_inner_L_symm, real_inner_comm, pow_two,
    Module.End.mul_apply]
  exact real_inner_le_norm _ _

private theorem c1_exists_resolvent_bound (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : DifferentialForm I M 2,
      ‖smoothFormToAlternatingL2 g 2 α‖ ≤
        K * ‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) α)‖ := by
  refine ⟨‖twoFormCurvatureShiftedResolvent g ^ 2‖,
    (twoFormCurvatureShiftedResolvent g ^ 2).opNorm_nonneg, fun α => ?_⟩
  have h := twoFormCurvatureShiftedResolvent_pow_smoothForm3 g o 2 α
  calc
    _ = ‖(twoFormCurvatureShiftedResolvent g ^ 2) (smoothFormToAlternatingL2 g 2
          ((c1Shift g o ^ 2) α))‖ := by rw [c1Shift, h]
    _ ≤ _ := (twoFormCurvatureShiftedResolvent g ^ 2).le_opNorm _

private theorem c1_le_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy two_ne_zero).mp h

/-- The forcing estimate behind the `d⋆` remainder: with `‖F‖ ≤ A s²` and
`‖(Δ + c)² F‖ ≤ A`, one shifted Hodge Laplacian of `d⋆F` is bounded by `A`. -/
private theorem c1_forcing (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {A s : ℝ} (hA : 0 ≤ A) (hs0 : 0 < s) (hs1 : s ≤ 1) (F : DifferentialForm I M 2)
    (hF : ‖smoothFormToAlternatingL2 g 2 F‖ ≤ A * s ^ 2)
    (hLF : ‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) F)‖ ≤ A) :
    ‖smoothFormToAlternatingL2 g 2 (c1Shift g o (dStar3 g o F))‖ ≤ A := by
  have e1 := (c1_shift_sq_le g o F).trans (mul_le_mul hLF hF (norm_nonneg _) hA)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have e1' : ‖smoothFormToAlternatingL2 g 2 (c1Shift g o F)‖ ≤ A :=
    c1_le_of_sq_le (norm_nonneg _) hA
      (e1.trans (by nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg hA hA)]))
  have e2 : ‖smoothFormToAlternatingL2 g 2 (c1Shift g o (dStar3 g o F))‖ ^ 2 ≤ A ^ 2 := by
    rw [← c1_dStar_shift]
    refine (c1_dStar_sq_le g o (c1Shift g o F)).trans ?_
    refine (real_inner_le_norm _ _).trans ?_
    have hsq : c1Shift g o (c1Shift g o F) = (c1Shift g o ^ 2) F := by
      rw [pow_two, Module.End.mul_apply]
    rw [hsq, sq A]
    exact mul_le_mul hLF e1' (norm_nonneg _) hA
  exact c1_le_of_sq_le (norm_nonneg _) hA e2

private theorem c1_shift_le (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {K : ℝ} (hK : 0 ≤ K) (X : DifferentialForm I M 2)
    (hres : ‖smoothFormToAlternatingL2 g 2 X‖ ≤
      K * ‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) X)‖) :
    ‖smoothFormToAlternatingL2 g 2 (c1Shift g o X)‖ ≤
      (K + 1) * ‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) X)‖ := by
  have hm := norm_nonneg (smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) X))
  have hq := (c1_shift_sq_le g o X).trans (mul_le_mul_of_nonneg_left hres hm)
  apply c1_le_of_sq_le (norm_nonneg _) (mul_nonneg (by linarith) hm)
  nlinarith [mul_nonneg hK (mul_nonneg hm hm)]

private theorem c1_pt (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {C₁ : ℝ}
    (hlate : ∀ (τ : ℝ) (hτ : 0 < τ) (α : DifferentialForm I M 2) (x : M),
      (twoFormMetricData g x).inner
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x)
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2 (c1Shift g o α)‖ ^ 2)
    (τ : ℝ) (hτ : 0 < τ) (X : DifferentialForm I M 2) (x : M) :
    (twoFormMetricData g x).inner
        (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 (dStar3 g o X)) x)
        (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 (dStar3 g o X)) x) ≤
      C₁ ^ 2 * (‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) X)‖ *
        ‖smoothFormToAlternatingL2 g 2 (c1Shift g o X)‖) := by
  refine (hlate τ hτ (dStar3 g o X) x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← c1_dStar_shift]
  refine (c1_dStar_sq_le g o (c1Shift g o X)).trans ((real_inner_le_norm _ _).trans_eq ?_)
  rw [pow_two, Module.End.mul_apply]

private theorem c1_split_value (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {τ : ℝ} (hτ : 0 < τ) (P₁ P₂ : DifferentialForm I M 2) (x : M) :
    smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 (dStar3 g o P₁)) x -
        dStar3 g o P₂ x =
      smoothTwoFormHeatSemigroup3 g o τ hτ
          (smoothFormToAlternatingL2 g 2 (dStar3 g o (P₁ - P₂))) x +
        (smoothTwoFormHeatSemigroup3 g o τ hτ
          (smoothFormToAlternatingL2 g 2 (dStar3 g o P₂)) x - dStar3 g o P₂ x) := by
  have h : smoothTwoFormHeatSemigroup3 g o τ hτ
      (smoothFormToAlternatingL2 g 2 (dStar3 g o (P₁ - P₂))) =
      smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 (dStar3 g o P₁)) -
        smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 (dStar3 g o P₂)) := by
    rw [map_sub, map_sub, map_sub]
  rw [h, DifferentialForm.sub_apply]
  module

private theorem c1_terminal (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {C₁ K : ℝ} (hK : 0 ≤ K)
    (hlate : ∀ (τ : ℝ) (hτ : 0 < τ) (α : DifferentialForm I M 2) (x : M),
      (twoFormMetricData g x).inner
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x)
          (smoothTwoFormHeatSemigroup3 g o τ hτ (smoothFormToAlternatingL2 g 2 α) x) ≤
        C₁ ^ 2 * ‖smoothFormToAlternatingL2 g 2 (c1Shift g o α)‖ ^ 2)
    (hres : ∀ α : DifferentialForm I M 2, ‖smoothFormToAlternatingL2 g 2 α‖ ≤
      K * ‖smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) α)‖)
    (P : ℝ → DifferentialForm I M 2) (t : ℝ)
    (hterm : ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
      ((c1Shift g o ^ 2) (P s))) (Set.Iic t) t) (x : M) :
    Filter.Tendsto (fun s => if h : 0 < t - s then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - s) h
          (smoothFormToAlternatingL2 g 2 (P s))) x else 0) (𝓝[<] t)
      (𝓝 (dStar3 g o (P t) x)) := by
  apply c1_tendsto_of_metric_inner_tendsto_zero (twoFormMetricData g x)
  have hcont := ((hterm.mono Set.Iio_subset_Iic_self).tendsto.sub_const
    (smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) (P t)))).norm
  rw [sub_self, norm_zero] at hcont
  have h1 := ((hcont.pow 2).const_mul (C₁ ^ 2 * (K + 1))).const_mul 2
  rw [zero_pow two_ne_zero, mul_zero, mul_zero] at h1
  have hγ := tendsto_twoFormHeat_terminal3 g o (fun _ => dStar3 g o (P t)) t
    continuousWithinAt_const x
  have h2 := (c1_tendsto_inner_self (twoFormMetricData g x) _ _ hγ).const_mul 2
  rw [mul_zero] at h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun s => (twoFormMetricData g x).inner_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hτ : 0 < t - s := sub_pos.mpr (Set.mem_Iio.mp hs)
  simp only [hτ, ↓reduceDIte]
  rw [dStar3_smoothTwoFormHeatSemigroup3, c1_split_value g o hτ (P s) (P t) x]
  refine (c1_metric_inner_add_le (twoFormMetricData g x) _ _).trans ?_
  have hX : smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) (P s - P t)) =
      smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) (P s)) -
        smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) (P t)) := by
    rw [map_sub, map_sub]
  have hm := norm_nonneg (smoothFormToAlternatingL2 g 2 ((c1Shift g o ^ 2) (P s - P t)))
  have hfirst := (c1_pt g o hlate (t - s) hτ (P s - P t) x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (c1_shift_le g o hK (P s - P t) (hres _)) hm) (sq_nonneg C₁))
  rw [hX] at hfirst
  nlinarith [hfirst]

/-- **Pointwise Duhamel remainder bound for `d⋆` of heat-kernel columns.** Under exactly
the hypotheses of the column remainder engine (`exists_twoFormHeat_column_remainder_bound3`),
if `d⋆` of the heat-evolved early values of `P` converges weakly at `x` to `k` (every fibre
pairing converges), then `k` and
`(d⋆ P t)(x)` differ by `O(A t)` in the fibre metric, with a constant independent of `x`,
`t`, `A`, `P` and `F`. -/
theorem exists_twoFormHeat_dStar_column_remainder_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (P F : ℝ → DifferentialForm I M 2)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
        (smoothFormToAlternatingL2 g 2 (F s) -
          smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o (P s))) s) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (F s))‖ ≤ A) →
      ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacian3Two g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (P s))) (Set.Iic t) t →
      ∀ (x : M) (k : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        Filter.Tendsto (fun ε => (twoFormMetricData g x).inner w (if h : 0 < t - ε then
          dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - ε) h
            (smoothFormToAlternatingL2 g 2 (P ε))) x
          else 0)) (𝓝[>] 0) (𝓝 ((twoFormMetricData g x).inner w k))) →
      (twoFormMetricData g x).inner (k - dStar3 g o (P t) x) (k - dStar3 g o (P t) x) ≤
        (C * A * t) ^ 2 := by
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberInner_bound_one3 g o
  obtain ⟨K, hK, hres⟩ := c1_exists_resolvent_bound g o
  refine ⟨C₁, hC₁, fun A hA P F t ht ht1 hP hF hLF hterm x k hinit => ?_⟩
  have hend := c1_terminal g o hK hlate hres P t hterm x
  have hΦ0 := hinit (k - dStar3 g o (P t) x)
  have hΦ1 := (((twoFormMetricData g x).innerCLM (k - dStar3 g o (P t) x)).continuous.tendsto
    (dStar3 g o (P t) x)).comp hend
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt
      (fun r => (twoFormMetricData g x).inner (k - dStar3 g o (P t) x) (if h : 0 < t - r then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - r) h
          (smoothFormToAlternatingL2 g 2 (P r))) x else 0))
      ((twoFormMetricData g x).inner (k - dStar3 g o (P t) x) (if h : 0 < t - s then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - s) h
          (smoothFormToAlternatingL2 g 2 (F s))) x else 0)) s := by
    intro s hs
    rw [dite_eq_left (sub_pos.mpr hs.2)]
    exact c1_hasDerivAt g o P F (sub_pos.mpr hs.2) (hP s hs) x _
  have hbound : ∀ s ∈ Set.Ioo 0 t,
      |(twoFormMetricData g x).inner (k - dStar3 g o (P t) x) (if h : 0 < t - s then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - s) h
          (smoothFormToAlternatingL2 g 2 (F s))) x else 0)| ≤
      Real.sqrt ((twoFormMetricData g x).inner (k - dStar3 g o (P t) x)
        (k - dStar3 g o (P t) x)) * (C₁ * A) := by
    intro s hs
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    rw [dite_eq_left hτ, dStar3_smoothTwoFormHeatSemigroup3]
    refine c1_metric_abs_inner_le (twoFormMetricData g x) _ _ (Real.sqrt_nonneg _)
      (mul_nonneg hC₁ hA) (Real.sq_sqrt ((twoFormMetricData g x).inner_nonneg _)).ge ?_
    have hf := c1_forcing g o hA hs.1 (hs.2.le.trans ht1) (F s) (hF s hs) (hLF s hs)
    refine (hlate (t - s) hτ (dStar3 g o (F s)) x).trans ?_
    calc
      _ ≤ C₁ ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hf 2) (sq_nonneg _)
      _ = (C₁ * A) ^ 2 := by ring
  have hmain := c1_abs_sub_le_of_deriv_bound hderiv hbound ht hΦ0 hΦ1
  have hq : ((twoFormMetricData g x).innerCLM (k - dStar3 g o (P t) x)) (dStar3 g o (P t) x) -
      (twoFormMetricData g x).inner (k - dStar3 g o (P t) x) k =
        -(twoFormMetricData g x).inner (k - dStar3 g o (P t) x) (k - dStar3 g o (P t) x) := by
    rw [MetricFiberData.innerCLM_apply]
    simp only [MetricFiberData.inner, map_sub, LinearMap.sub_apply]
    ring
  rw [hq, abs_neg, abs_of_nonneg ((twoFormMetricData g x).inner_nonneg _)] at hmain
  apply c1_le_sq_of_le_sqrt_mul ((twoFormMetricData g x).inner_nonneg _)
    (mul_nonneg (mul_nonneg hC₁ hA) ht.le)
  calc
    _ ≤ _ := hmain
    _ = _ := by ring

end Analysis

end DStarColumnRemainder

section DStarInitialLimit
open Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem c1i_fiber_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem c1i_sub_apply (α β : DifferentialForm I M 2) (y : M) : (α - β) y = α y - β y := by
  rw [DifferentialForm.sub_apply]
  module

private theorem c1i_time_congr (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o a ha f = smoothTwoFormHeatSemigroup3 g o b hb f := by
  subst h
  rfl

private theorem c1i_split (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hat : a < τ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o τ hτ f =
      smoothTwoFormHeatSemigroup3 g o a ha (twoFormHeatSemigroup3 g o (τ - a) f) := by
  rw [c1i_time_congr g o hτ (by linarith : 0 < a + (τ - a)) (by ring) f,
    smoothTwoFormHeatSemigroup_apply_add3 g o a (τ - a) ha (sub_pos.mpr hat).le f]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem c1i_abs_ext_le (g : SmoothRiemannianMetric I M) (y : M)
    (u v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    |metricExteriorInnerAt g y u v| ≤
      Real.sqrt (metricExteriorInnerAt g y u u) * Real.sqrt (metricExteriorInnerAt g y v v) := by
  rw [← Real.sqrt_mul (metricExteriorInnerAt_self_nonneg g y u)]
  exact Real.abs_le_sqrt (metricExteriorInnerAt_sq_le g y u v)

/-- Smooth heat flow of a fixed L² vector is uniformly continuous in positive time, uniformly
on the manifold. -/
private theorem c1i_uniform_time (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {σ : ℝ} (hσ : 0 < σ) (k : (tensorL2AlternatingProjection g 2).range) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧ (∀ ε, 0 ≤ δ ε) ∧
      ∀ ε (hε : 0 < ε) (hεσ : ε < σ / 2) (y : M),
        metricExteriorInnerAt g y
            (smoothTwoFormHeatSemigroup3 g o (σ - ε) (by linarith) k y -
              smoothTwoFormHeatSemigroup3 g o σ hσ k y)
            (smoothTwoFormHeatSemigroup3 g o (σ - ε) (by linarith) k y -
              smoothTwoFormHeatSemigroup3 g o σ hσ k y) ≤ δ ε ^ 2 := by
  have h0 : 0 < σ / 2 := half_pos hσ
  obtain ⟨C, hC, hev⟩ := exists_uniform_twoFormHeat_evaluation_bound3 g o (σ / 2) h0
  refine ⟨fun ε => C * ‖twoFormHeatSemigroup3 g o (σ / 2 - ε) k -
    twoFormHeatSemigroup3 g o (σ / 2) k‖, ?_, fun ε => mul_nonneg hC (norm_nonneg _), ?_⟩
  · have hcont := (twoFormHeatSemigroup_hasDerivAt3 g o h0 k).continuousAt
    have hshift : Tendsto (fun ε : ℝ => σ / 2 - ε) (𝓝[>] 0) (𝓝 (σ / 2)) := by
      have h := (tendsto_const_nhds (x := σ / 2) (f := 𝓝 (0 : ℝ))).sub
        (Filter.tendsto_id (x := 𝓝 (0 : ℝ)))
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h1 := ((hcont.tendsto.comp hshift).sub_const
      (twoFormHeatSemigroup3 g o (σ / 2) k)).norm
    rw [sub_self, norm_zero] at h1
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    exact h2
  · intro ε hε hεσ y
    have hd : smoothTwoFormHeatSemigroup3 g o (σ - ε) (by linarith) k y -
        smoothTwoFormHeatSemigroup3 g o σ hσ k y =
        smoothTwoFormHeatSemigroup3 g o (σ / 2) h0
          (twoFormHeatSemigroup3 g o (σ / 2 - ε) k - twoFormHeatSemigroup3 g o (σ / 2) k) y := by
      rw [c1i_split g o h0 (by linarith : (0 : ℝ) < σ - ε) (by linarith : σ / 2 < σ - ε) k,
        c1i_split g o h0 hσ (by linarith : σ / 2 < σ) k, map_sub, c1i_sub_apply,
        show σ - ε - σ / 2 = σ / 2 - ε by ring, show σ - σ / 2 = σ / 2 by ring]
    rw [hd]
    refine (hev _ y).trans_eq ?_
    ring

/-- **Weak initial limit for `d⋆` of shifted heat flow.** If a family of smooth two-forms
`P ε` converges weakly to the point mass `δ_p a` against every smooth test form and is
bounded in L¹, then for every `t > 0`, every point `x` and every fibre covector `w`, the
pairing of `w` with `d⋆` of the heat flow of `P ε` at the moving time `t - ε` converges to the
pairing with `d⋆` of the heat-kernel column `K(t, ·, p) a` at `x`. -/
theorem tendsto_inner_dStar3_shifted_column_of_weak3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (P : ℝ → DifferentialForm I M 2) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hweak : ∀ ψ : DifferentialForm I M 2,
      Tendsto (fun ε => ∫ y, metricExteriorInnerAt g y (ψ y) (P ε y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0)
        (𝓝 (metricExteriorInnerAt g p (ψ p) a)))
    (hL1 : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B)
    (t : ℝ) (ht : 0 < t) (x : M) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    Tendsto (fun ε => (twoFormMetricData g x).inner w (if h : 0 < t - ε then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - ε) h
          (smoothFormToAlternatingL2 g 2 (P ε))) x else 0)) (𝓝[>] 0)
      (𝓝 ((twoFormMetricData g x).inner w
        (dStar3 g o (twoFormHeatColumn3 g o t ht p a) x))) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨B, hB⟩ := hL1
  have hb : 0 < t / 8 := by positivity
  have hσ : 0 < t - 2 * (t / 8) := by linarith
  let k := smoothFormToAlternatingL2 g 2 (dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t / 8) hb
    (twoFormHeatEvaluationAdjoint3 g o (t / 8) hb x w)))
  let ψ := smoothTwoFormHeatSemigroup3 g o (t - 2 * (t / 8)) hσ k
  obtain ⟨δ, hδ, hδ0, hδb⟩ := c1i_uniform_time g o hσ k
  -- the target value
  have htarget : (twoFormMetricData g x).inner w
      (dStar3 g o (twoFormHeatColumn3 g o t ht p a) x) =
      2 * metricExteriorInnerAt g p (ψ p) a := by
    have h1 := inner_dStar3_smoothTwoFormHeatSemigroup3_eq g o hb (half_pos ht)
      (by linarith : 2 * (t / 8) < t / 2) x w (twoFormHeatEvaluationAdjoint3 g o (t / 2)
        (half_pos ht) p a)
    change (twoFormMetricData g x).inner w (dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t / 2)
      (half_pos ht) (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) p a)) x) = _
    rw [h1, real_inner_comm, twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3,
      c1i_fiber_inner_exterior, metricExteriorInnerAt_symm]
    congr 2
    have hψ : ψ = smoothTwoFormHeatSemigroup3 g o (t / 2) (half_pos ht)
        (twoFormHeatSemigroup3 g o (t / 2 - 2 * (t / 8)) k) := by
      show smoothTwoFormHeatSemigroup3 g o (t - 2 * (t / 8)) hσ k = _
      rw [c1i_split g o (half_pos ht) hσ (by linarith : t / 2 < t - 2 * (t / 8)) k,
        show t - 2 * (t / 8) - t / 2 = t / 2 - 2 * (t / 8) by ring]
    rw [hψ]
  rw [htarget]
  -- eventual rewriting of the moving pairing
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (twoFormMetricData g x).inner w (if h : 0 < t - ε then
        dStar3 g o (smoothTwoFormHeatSemigroup3 g o (t - ε) h
          (smoothFormToAlternatingL2 g 2 (P ε))) x else 0) =
      2 * (∫ y, metricExteriorInnerAt g y (ψ y) (P ε y)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) +
        2 * (∫ y, metricExteriorInnerAt g y
          (((if h : 0 < t - 2 * (t / 8) - ε then
              smoothTwoFormHeatSemigroup3 g o (t - 2 * (t / 8) - ε) h k else 0) - ψ) y)
            (P ε y) ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (t - 2 * (t / 8)) / 2 by linarith)]
      with ε hε
    have hε1 : 0 < t - ε := by linarith [hε.2]
    have hε2 : 0 < t - 2 * (t / 8) - ε := by linarith [hε.2]
    rw [dite_eq_left hε1, dite_eq_left hε2,
      inner_dStar3_smoothTwoFormHeatSemigroup3_eq g o hb hε1 (by linarith [hε.2]) x w,
      ← smoothTwoFormHeatSemigroup_toL23 g o _ (by linarith [hε.2]),
      smoothFormToAlternatingL2_inner]
    unfold metricFormL2Inner
    rw [← mul_add, ← integral_add (integrable_metricExteriorInnerAt g _ _)
      (integrable_metricExteriorInnerAt g _ _)]
    norm_num only [Nat.factorial_two, Nat.cast_ofNat]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [← metricExteriorInnerAt_add_left, c1i_sub_apply, add_sub_cancel,
      c1i_time_congr g o (by linarith [hε.2]) hε2 (by ring)]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hmain := (hweak ψ).const_mul 2
  rw [show 2 * metricExteriorInnerAt g p (ψ p) a = 2 * metricExteriorInnerAt g p (ψ p) a + 2 * 0
    by ring]
  refine hmain.add (Tendsto.const_mul 2 ?_)
  -- the moving error term
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      abs (∫ y, metricExteriorInnerAt g y
          (((if h : 0 < t - 2 * (t / 8) - ε then
              smoothTwoFormHeatSemigroup3 g o (t - 2 * (t / 8) - ε) h k else 0) - ψ) y)
            (P ε y) ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ δ ε * B := by
    filter_upwards [hB, Ioo_mem_nhdsGT (show (0 : ℝ) < (t - 2 * (t / 8)) / 2 by linarith)]
      with ε hBε hε
    have hε2 : 0 < t - 2 * (t / 8) - ε := by linarith [hε.2]
    rw [dite_eq_left hε2]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt : ∀ y, |metricExteriorInnerAt g y
        ((smoothTwoFormHeatSemigroup3 g o (t - 2 * (t / 8) - ε) hε2 k - ψ) y) (P ε y)| ≤
        δ ε * Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y)) := by
      intro y
      refine (c1i_abs_ext_le g y _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (hδ0 ε))
      · rw [c1i_sub_apply]
        refine Real.sqrt_le_iff.mpr ⟨hδ0 ε, ?_⟩
        exact hδb ε hε.1 hε.2 y
      · apply Real.sqrt_le_sqrt
        rw [c1i_fiber_inner_exterior]
        linarith [metricExteriorInnerAt_self_nonneg g y (P ε y)]
    have hcont : Continuous fun y =>
        Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y)) := by
      have h := (contMDiff_metricExteriorInnerAt g (P ε) (P ε)).continuous
      refine Real.continuous_sqrt.comp ?_
      exact ((continuous_const : Continuous fun _ : M => (2 : ℝ)).mul h).congr
        fun y => (c1i_fiber_inner_exterior g y _ _).symm
    have hint : Integrable (fun y => Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y)))
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      simpa using hcont.continuousOn.integrableOn_compact isCompact_univ
    calc
      _ ≤ ∫ y, δ ε * Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_mono (integrable_metricExteriorInnerAt g _ _).abs (hint.const_mul _) hpt
      _ = δ ε * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
      _ ≤ δ ε * B := mul_le_mul_of_nonneg_left hBε (hδ0 ε)
  have hlim : Tendsto (fun ε => δ ε * B) (𝓝[>] 0) (𝓝 0) := by
    have h := hδ.mul_const B
    rwa [zero_mul] at h
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound) hlim

end Analysis

end DStarInitialLimit

end IndexTheory
