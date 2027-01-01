import IndexTheory.Analysis.TwoFormHeatKernelTimeRegularity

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

namespace IndexTheory.Analysis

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
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem shifted_fiber_inner (x : M)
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
private theorem shifted_continuous_fiberNorm (α : DifferentialForm I M 2) :
    Continuous (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))) := by
  simp_rw [shifted_fiber_inner]
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (contMDiff_metricExteriorInnerAt g α α).continuous)

omit [I.Boundaryless] in
private theorem shifted_integrable_fiberNorm (α : DifferentialForm I M 2) :
    Integrable (fun y => Real.sqrt ((twoFormMetricData g y).inner (α y) (α y)))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (shifted_continuous_fiberNorm g α).continuousOn.integrableOn_compact
    isCompact_univ

private theorem shifted_evaluationAdjoint_norm_le (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      ‖twoFormHeatEvaluationAdjoint g o a ha y v‖ ≤
        C * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_evaluation_bound g o a ha
  refine ⟨Real.sqrt 2 * C, by positivity, fun y v => ?_⟩
  let f := twoFormHeatEvaluationAdjoint g o a ha y v
  let D := twoFormMetricData g y
  have hinner : ‖f‖ ^ 2 = D.inner v (twoFormHeatEvaluation g o a ha y f) := by
    rw [← real_inner_self_eq_norm_sq]
    exact twoFormHeatEvaluationAdjoint_inner g o a ha y v f
  have hcs := shifted_abs_inner_le D v (twoFormHeatEvaluation g o a ha y f)
  have hE : Real.sqrt (D.inner (twoFormHeatEvaluation g o a ha y f)
      (twoFormHeatEvaluation g o a ha y f)) ≤ Real.sqrt 2 * C * ‖f‖ := by
    have h := hbound f y
    have h2 : D.inner (twoFormHeatEvaluation g o a ha y f)
        (twoFormHeatEvaluation g o a ha y f) ≤ (Real.sqrt 2 * C * ‖f‖) ^ 2 := by
      rw [shifted_fiber_inner, twoFormHeatEvaluation_apply, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact (Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq (by positivity)).le
  have hsq : ‖f‖ * ‖f‖ ≤ (Real.sqrt 2 * C * Real.sqrt (D.inner v v)) * ‖f‖ := by
    calc
      ‖f‖ * ‖f‖ = D.inner v (twoFormHeatEvaluation g o a ha y f) := by rw [← hinner, sq]
      _ ≤ |D.inner v (twoFormHeatEvaluation g o a ha y f)| := le_abs_self _
      _ ≤ Real.sqrt (D.inner v v) * Real.sqrt (D.inner (twoFormHeatEvaluation g o a ha y f)
          (twoFormHeatEvaluation g o a ha y f)) := hcs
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
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w (twoFormHeatKernel g o τ hτ x y v) =
      ⟪twoFormHeatEvaluationAdjoint g o a ha x w,
        twoFormHeatSemigroup g o c (twoFormHeatEvaluationAdjoint g o a ha y v)⟫_ℝ := by
  subst h
  rw [twoFormHeatKernel_add g o (a + c) a (by linarith) ha x y,
    twoFormHeatEvaluationAdjoint_inner]
  exact congrArg (fun β : DifferentialForm I M 2 => (twoFormMetricData g x).inner w (β x))
    (smoothTwoFormHeatSemigroup_apply_add g o a c ha hc
      (twoFormHeatEvaluationAdjoint g o a ha y v))

private theorem shifted_kernel_sub_pair (a c₁ c₂ τ₁ τ₂ : ℝ) (ha : 0 < a)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (h₁ : τ₁ = a + c₁ + a) (h₂ : τ₂ = a + c₂ + a) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w
        (twoFormHeatKernel g o τ₁ hτ₁ x y v - twoFormHeatKernel g o τ₂ hτ₂ x y v) =
      ⟪twoFormHeatSemigroup g o c₁ (twoFormHeatEvaluationAdjoint g o a ha x w) -
          twoFormHeatSemigroup g o c₂ (twoFormHeatEvaluationAdjoint g o a ha x w),
        twoFormHeatEvaluationAdjoint g o a ha y v⟫_ℝ := by
  have hs₁ : ⟪twoFormHeatSemigroup g o c₁ (twoFormHeatEvaluationAdjoint g o a ha x w),
      twoFormHeatEvaluationAdjoint g o a ha y v⟫_ℝ =
      ⟪twoFormHeatEvaluationAdjoint g o a ha x w,
        twoFormHeatSemigroup g o c₁ (twoFormHeatEvaluationAdjoint g o a ha y v)⟫_ℝ :=
    (twoFormHeatSemigroup_isSelfAdjoint g o hc₁).isSymmetric _ _
  have hs₂ : ⟪twoFormHeatSemigroup g o c₂ (twoFormHeatEvaluationAdjoint g o a ha x w),
      twoFormHeatEvaluationAdjoint g o a ha y v⟫_ℝ =
      ⟪twoFormHeatEvaluationAdjoint g o a ha x w,
        twoFormHeatSemigroup g o c₂ (twoFormHeatEvaluationAdjoint g o a ha y v)⟫_ℝ :=
    (twoFormHeatSemigroup_isSelfAdjoint g o hc₂).isSymmetric _ _
  have hsub : (twoFormMetricData g x).inner w
      (twoFormHeatKernel g o τ₁ hτ₁ x y v - twoFormHeatKernel g o τ₂ hτ₂ x y v) =
      (twoFormMetricData g x).inner w (twoFormHeatKernel g o τ₁ hτ₁ x y v) -
        (twoFormMetricData g x).inner w (twoFormHeatKernel g o τ₂ hτ₂ x y v) :=
    map_sub ((twoFormMetricData g x).flat w) _ _
  rw [hsub, shifted_kernel_pair g o a c₁ τ₁ ha hc₁ hτ₁ h₁,
    shifted_kernel_pair g o a c₂ τ₂ ha hc₂ hτ₂ h₂, inner_sub_left, hs₁, hs₂]

private theorem shifted_pair_modulus (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ →
        ∀ (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
          |(twoFormMetricData g x).inner w
            (twoFormHeatKernel g o τ hτ x y v - twoFormHeatKernel g o t ht x y v)| ≤
            η τ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  have ha : 0 < t / 4 := by positivity
  obtain ⟨C, hC, hadj⟩ := shifted_evaluationAdjoint_norm_le g o (t / 4) ha
  let φ := twoFormHeatEvaluationAdjoint g o (t / 4) ha x w
  refine ⟨fun τ => ‖twoFormHeatSemigroup g o (τ - t / 2) φ -
      twoFormHeatSemigroup g o (t / 2) φ‖ * C,
    fun τ => mul_nonneg (norm_nonneg _) hC, ?_, ?_⟩
  · have hc : ContinuousAt (fun s : ℝ => twoFormHeatSemigroup g o s φ) (t / 2) :=
      ((twoFormHeatSemigroup g o).continuousOn_apply φ).continuousAt
        (Ici_mem_nhds (by positivity))
    have hshift : Filter.Tendsto (fun τ : ℝ => τ - t / 2) (nhds t) (nhds (t / 2)) := by
      have h : Filter.Tendsto (fun τ : ℝ => τ - t / 2) (nhds t) (nhds (t - t / 2)) :=
        (continuous_sub_right (t / 2)).tendsto t
      have he : t - t / 2 = t / 2 := by ring
      rwa [he] at h
    have h1 : Filter.Tendsto (fun τ : ℝ => twoFormHeatSemigroup g o (τ - t / 2) φ)
        (nhds t) (nhds (twoFormHeatSemigroup g o (t / 2) φ)) := hc.tendsto.comp hshift
    have h2 := ((h1.sub_const (twoFormHeatSemigroup g o (t / 2) φ)).norm).mul_const C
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
        ∀ (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
          ‖twoFormHeatKernel g o τ hτ x y v - twoFormHeatKernel g o t ht x y v‖ ≤
            η τ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  let D := twoFormMetricData g x
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  choose η hη0 hηt hηb using fun i => shifted_pair_modulus g o t ht x (D.flat.symm (b.coord i))
  refine ⟨fun τ => ∑ i, η i τ * ‖b i‖,
    fun τ => Finset.sum_nonneg (fun i _ => mul_nonneg (hη0 i τ) (norm_nonneg _)), ?_, ?_⟩
  · have h := tendsto_finsetSum Finset.univ (fun i _ => (hηt i).mul_const ‖b i‖)
    simpa only [zero_mul, Finset.sum_const_zero] using h
  · intro τ hτ hlt y v
    calc
      ‖twoFormHeatKernel g o τ hτ x y v - twoFormHeatKernel g o t ht x y v‖ ≤
          ∑ i, |D.inner (D.flat.symm (b.coord i))
            (twoFormHeatKernel g o τ hτ x y v - twoFormHeatKernel g o t ht x y v)| * ‖b i‖ :=
        shifted_norm_le_sum D _
      _ ≤ ∑ i, (η i τ * Real.sqrt ((twoFormMetricData g y).inner v v)) * ‖b i‖ :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hηb i τ hτ hlt y v) (norm_nonneg _))
      _ = (∑ i, η i τ * ‖b i‖) * Real.sqrt ((twoFormMetricData g y).inner v v) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem shifted_L1_modulus (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ η : ℝ → ℝ, (∀ τ, 0 ≤ η τ) ∧ Filter.Tendsto η (nhds t) (nhds 0) ∧
      ∀ (τ : ℝ) (hτ : 0 < τ), t / 2 < τ → ∀ α : DifferentialForm I M 2,
        ‖smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 α) x -
          smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α) x‖ ≤
          η τ * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
            ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  obtain ⟨η, hη0, hηt, hηb⟩ := shifted_norm_modulus g o t ht x
  refine ⟨η, hη0, hηt, fun τ hτ hlt α => ?_⟩
  have h₁ := integrable_twoFormHeatKernel_apply g o τ hτ x α
  have h₂ := integrable_twoFormHeatKernel_apply g o t ht x α
  have hn := shifted_integrable_fiberNorm g α
  rw [← twoFormHeatKernel_integral g o τ hτ x α, ← twoFormHeatKernel_integral g o t ht x α,
    ← integral_sub h₁ h₂]
  calc
    ‖∫ y, (twoFormHeatKernel g o τ hτ x y (α y) - twoFormHeatKernel g o t ht x y (α y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g‖ ≤
        ∫ y, ‖twoFormHeatKernel g o τ hτ x y (α y) - twoFormHeatKernel g o t ht x y (α y)‖
          ∂riemannianVolumeMeasure (I := I) (M := M) g := norm_integral_le_integral_norm _
    _ ≤ ∫ y, η τ * Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      integral_mono (h₁.sub h₂).norm (hn.const_mul _) (fun y => hηb τ hτ hlt y (α y))
    _ = η τ * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _

/-- For a fixed output point and output covector, the pairing of the actual
heat kernel is continuous in time at every positive time, uniformly in the
input point and in the input covector measured by the fibre metric there. -/
theorem eventually_twoFormHeatKernel_pairing_sub_le (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      |(twoFormMetricData g x).inner w
        (twoFormHeatKernel g o τ hτ x y v - twoFormHeatKernel g o t ht x y v)| ≤
        δ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_pair_modulus g o t ht x w
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ y v
  exact (hηb τ hτ hlt y v).trans (mul_le_mul_of_nonneg_right hη.le (Real.sqrt_nonneg _))

/-- For a fixed output point, the actual heat kernel is continuous in time at
every positive time in the norm of the output fibre, uniformly in the input
point and in the input covector measured by the fibre metric there. -/
theorem eventually_twoFormHeatKernel_sub_norm_le (t : ℝ) (ht : 0 < t) (x : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ),
      ‖twoFormHeatKernel g o τ hτ x y v - twoFormHeatKernel g o t ht x y v‖ ≤
        δ * Real.sqrt ((twoFormMetricData g y).inner v v) := by
  obtain ⟨η, -, hηt, hηb⟩ := shifted_norm_modulus g o t ht x
  filter_upwards [hηt.eventually (gt_mem_nhds hδ),
    lt_mem_nhds (show t / 2 < t by linarith)] with τ hη hlt hτ y v
  exact (hηb τ hτ hlt y v).trans (mul_le_mul_of_nonneg_right hη.le (Real.sqrt_nonneg _))

/-- At a fixed output point, the heat flow of smooth two-forms is continuous in
time at every positive time, uniformly over inputs of bounded L¹ norm for the
fibre metric. -/
theorem eventually_twoFormHeat_sub_norm_le_integral (t : ℝ) (ht : 0 < t) (x : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in nhds t, ∀ (hτ : 0 < τ) (α : DifferentialForm I M 2),
      ‖smoothTwoFormHeatSemigroup g o τ hτ (smoothFormToAlternatingL2 g 2 α) x -
        smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α) x‖ ≤
        δ * ∫ y, Real.sqrt ((twoFormMetricData g y).inner (α y) (α y))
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
theorem tendsto_twoFormHeat_moving_time {ι : Type*} {l : Filter ι}
    (P : ι → DifferentialForm I M 2) (s : ι → ℝ) (t : ℝ) (ht : 0 < t) (x : M)
    (c : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hs : Filter.Tendsto s l (nhds t))
    (hweak : Filter.Tendsto (fun i => ∫ y, twoFormHeatKernel g o t ht x y (P i y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) l (nhds c))
    (hL1 : ∃ B : ℝ, ∀ᶠ i in l,
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P i y) (P i y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) :
    Filter.Tendsto (fun i => if h : 0 < s i then
        smoothTwoFormHeatSemigroup g o (s i) h (smoothFormToAlternatingL2 g 2 (P i)) x
        else 0) l (nhds c) := by
  obtain ⟨η, hη0, hηt, hηb⟩ := shifted_L1_modulus g o t ht x
  obtain ⟨B, hB⟩ := hL1
  have hstatic : Filter.Tendsto
      (fun i => smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 (P i)) x)
      l (nhds c) :=
    Filter.Tendsto.congr (fun i => twoFormHeatKernel_integral g o t ht x (P i)) hweak
  have hbound : Filter.Tendsto (fun i => η (s i) * B) l (nhds 0) := by
    have h : Filter.Tendsto (fun i => η (s i)) l (nhds 0) := hηt.comp hs
    simpa only [zero_mul] using h.mul_const B
  have hdiff : Filter.Tendsto (fun i => (if h : 0 < s i then
        smoothTwoFormHeatSemigroup g o (s i) h (smoothFormToAlternatingL2 g 2 (P i)) x
        else 0) -
        smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 (P i)) x)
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
theorem tendsto_twoFormHeat_shifted_column
    (P : ℝ → DifferentialForm I M 2) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (ht : 0 < t) (x : M)
    (hweak : Filter.Tendsto (fun ε => ∫ y, twoFormHeatKernel g o t ht x y (P ε y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (twoFormHeatKernel g o t ht x p a)))
    (hL1 : ∃ B : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∫ y, Real.sqrt ((twoFormMetricData g y).inner (P ε y) (P ε y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ B) :
    Filter.Tendsto (fun ε => if h : 0 < t - ε then
        smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (twoFormHeatKernel g o t ht x p a)) := by
  have hshift : Filter.Tendsto (fun ε : ℝ => t - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds t) := by
    have h : Filter.Tendsto (fun ε : ℝ => t - ε) (nhds 0) (nhds (t - 0)) :=
      (continuous_sub_left t).tendsto 0
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact tendsto_twoFormHeat_moving_time g o P (fun ε => t - ε) t ht x
    (twoFormHeatKernel g o t ht x p a) hshift hweak hL1

end IndexTheory.Analysis
