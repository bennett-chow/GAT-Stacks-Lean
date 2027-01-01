/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionResolvent

/-!
# Strong regularization by the actual vector connection resolvent

The same resolvent produces contractions on true L² and native H¹. Positive
shifts tending to infinity recover every native element and every operator graph point.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual mass regularization is the positive shift times its resolvent. -/
def vectorConnectionRegularization (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g := r • vectorConnectionResolvent g r hr

/-- The native H¹ regularization uses the same produced solution and inclusion. -/
def vectorConnectionRegularizationH1 (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 :=
  r • ((vectorConnectionResolventH1 g r hr).comp (TensorH1ComplToTensorL2 g 1 0))

/-- The bounded operator approximation is the actual regularization defect times the shift. -/
def vectorConnectionYosida (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g :=
  r • (ContinuousLinearMap.id ℝ (TensorL2 1 0 g) - vectorConnectionRegularization g r hr)

/-- Mass regularization is a contraction on true vector L². -/
theorem vectorConnectionRegularization_contract (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    ‖vectorConnectionRegularization g r hr f‖ ≤ ‖f‖ := by
  change ‖r • vectorConnectionResolvent g r hr f‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  calc
    _ ≤ r * (r⁻¹ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (vectorConnectionResolvent_bounds g r hr f).1 hr.le
    _ = ‖f‖ := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- Regularized mass and its bounded output lie in the same actual operator graph. -/
theorem vectorConnectionRegularization_graph (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    (vectorConnectionRegularization g r hr f, vectorConnectionYosida g r hr f) ∈
      (vectorWeakConnectionLaplacian g).graph := by
  exact (vectorWeakConnectionLaplacian g).graph.smul_mem r
    (vectorConnectionResolvent_graph g r hr f)

/-- The bounded output has the safe twice-shift mass bound. -/
theorem vectorConnectionYosida_bound (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    ‖vectorConnectionYosida g r hr f‖ ≤ 2 * r * ‖f‖ := by
  change ‖r • (f-vectorConnectionRegularization g r hr f)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h := norm_sub_le f (vectorConnectionRegularization g r hr f)
  have hc := vectorConnectionRegularization_contract g r hr f
  nlinarith

/-- The actual inclusion intertwines the two produced regularizations. -/
theorem vectorConnectionRegularizationH1_inclusion (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (a : TensorH1Compl g 1 0) :
    TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) =
      vectorConnectionRegularization g r hr (TensorH1ComplToTensorL2 g 1 0 a) := by
  exact map_smul (TensorH1ComplToTensorL2 g 1 0) r _

private lemma regularization_weak (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (a b : TensorH1Compl g 1 0) :
    r * ⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) -
      TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ +
      ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a),
        tensorCovGradL2Compl g 1 0 b⟫_ℝ = 0 := by
  have hw := vectorConnectionResolventH1_weak g r hr (TensorH1ComplToTensorL2 g 1 0 a) b
  change r * ⟪TensorH1ComplToTensorL2 g 1 0
      (r • vectorConnectionResolventH1 g r hr (TensorH1ComplToTensorL2 g 1 0 a)) - _, _⟫_ℝ +
    ⟪tensorCovGradL2Compl g 1 0
      (r • vectorConnectionResolventH1 g r hr (TensorH1ComplToTensorL2 g 1 0 a)), _⟫_ℝ = _
  simp only [map_smul, inner_sub_left, real_inner_smul_left]
  nlinarith

/-- The exact energy comparison comes from testing the weak equation with its own defect. -/
theorem vectorConnectionRegularizationH1_energy (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (a : TensorH1Compl g 1 0) :
    r * ‖TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) -
      TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 +
      ‖tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a)‖ ^ 2 =
        ⟪tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a),
          tensorCovGradL2Compl g 1 0 a⟫_ℝ := by
  have h := regularization_weak g r hr a (vectorConnectionRegularizationH1 g r hr a-a)
  simp only [map_sub, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have hd : ‖TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) -
      TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 =
      ⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) -
        TensorH1ComplToTensorL2 g 1 0 a,
        TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a)⟫_ℝ -
      ⟪TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) -
        TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 a⟫_ℝ := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  rw [← hd] at h
  linarith

/-- The same regularization contracts the actual covariant-gradient norm and native H¹ norm. -/
theorem vectorConnectionRegularizationH1_contract (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (a : TensorH1Compl g 1 0) :
    ‖tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a)‖ ≤
      ‖tensorCovGradL2Compl g 1 0 a‖ ∧ ‖vectorConnectionRegularizationH1 g r hr a‖ ≤ ‖a‖ := by
  have he := vectorConnectionRegularizationH1_energy g r hr a
  have hcs := real_inner_le_norm
    (tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a))
    (tensorCovGradL2Compl g 1 0 a)
  have hg : ‖tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a)‖ ≤
      ‖tensorCovGradL2Compl g 1 0 a‖ := by
    nlinarith [mul_nonneg hr.le (sq_nonneg
      ‖TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationH1 g r hr a) -
        TensorH1ComplToTensorL2 g 1 0 a‖),
      norm_nonneg (tensorCovGradL2Compl g 1 0 a),
      norm_nonneg (tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationH1 g r hr a))]
  refine ⟨hg, ?_⟩
  have hm := vectorConnectionRegularization_contract g r hr (TensorH1ComplToTensorL2 g 1 0 a)
  rw [← vectorConnectionRegularizationH1_inclusion] at hm
  have h₁ := vectorH1_norm_sq_eq_mass_add_covGrad g (vectorConnectionRegularizationH1 g r hr a)
  have h₂ := vectorH1_norm_sq_eq_mass_add_covGrad g a
  nlinarith [norm_nonneg a, norm_nonneg (vectorConnectionRegularizationH1 g r hr a),
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hm,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hg]

/-- The bounded operator approximation has the actual symmetric pairing law. -/
theorem vectorConnectionYosida_symmetric (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f h : TensorL2 1 0 g) :
    ⟪vectorConnectionYosida g r hr f,h⟫_ℝ = ⟪f,vectorConnectionYosida g r hr h⟫_ℝ := by
  change ⟪r • (f-r • vectorConnectionResolvent g r hr f), h⟫_ℝ =
    ⟪f, r • (h-r • vectorConnectionResolvent g r hr h)⟫_ℝ
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    vectorConnectionResolvent_symmetric]

/-- The bounded operator approximation is nonnegative. -/
theorem vectorConnectionYosida_nonneg (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    0 ≤ ⟪vectorConnectionYosida g r hr f,f⟫_ℝ := by
  change 0 ≤ ⟪r • (f-vectorConnectionRegularization g r hr f),f⟫_ℝ
  rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have h := (real_inner_le_norm (vectorConnectionRegularization g r hr f) f).trans
    (mul_le_mul_of_nonneg_right (vectorConnectionRegularization_contract g r hr f)
      (norm_nonneg f))
  exact mul_nonneg hr.le (by nlinarith)

/-- On the actual domain the bounded output is the regularization of the same operator value. -/
theorem vectorConnectionYosida_domain (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (z : (vectorWeakConnectionLaplacian g).domain) :
    vectorConnectionYosida g r hr (z : TensorL2 1 0 g) =
      vectorConnectionRegularization g r hr (vectorWeakConnectionLaplacian g z) := by
  have h := vectorConnectionResolvent_inverse g r hr z
  rw [map_add, map_smul] at h
  change r • ((z : TensorL2 1 0 g)-r • vectorConnectionResolvent g r hr z) =
    r • vectorConnectionResolvent g r hr (vectorWeakConnectionLaplacian g z)
  congr 1
  apply sub_eq_of_eq_add
  simpa only [add_comm] using h.symm

private lemma norm_sq_to_tendsto {V : Type*} [NormedAddCommGroup V]
    {f : ℕ → V} {v : V} (h : Tendsto (fun n => ‖f n - v‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h

private lemma bounded_equicontinuous {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ℕ → V →L[ℝ] W) (h : ∀ n x, ‖T n x‖ ≤ ‖x‖) :
    Equicontinuous (fun n x => T n x) := by
  have he : Equicontinuous (fun n x => T n x) ↔ ∃ C : ℝ, ∀ n, ‖T n‖ ≤ C :=
    (NormedSpace.equicontinuous_TFAE T).out 2 6
  exact he.mpr ⟨1, fun n => (T n).opNorm_le_bound zero_le_one (by simpa using h n)⟩

private lemma resolvent_h1_small (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    ‖vectorConnectionResolventH1 g r hr f‖ ^ 2 ≤ (r⁻¹ ^ 2+r⁻¹) * ‖f‖ ^ 2 := by
  have he := (vectorConnectionResolvent_energy g r hr f).1
  have hn := (vectorConnectionResolvent_energy g r hr f).2
  have hb := (vectorConnectionResolvent_bounds g r hr f).1
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  have hc := (real_inner_le_norm f (vectorConnectionResolvent g r hr f)).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg f))
  have hp := mul_nonneg hr.le (sq_nonneg ‖vectorConnectionResolvent g r hr f‖)
  nlinarith

private lemma resolvent_h1_zero (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop)
    (f : TensorL2 1 0 g) :
    Tendsto (fun n => vectorConnectionResolventH1 g (r n) (hr n) f) atTop (𝓝 0) := by
  apply norm_sq_to_tendsto
  simp only [sub_zero]
  apply squeeze_zero (fun _ => sq_nonneg _) (fun n => resolvent_h1_small g (r n) (hr n) f)
  simpa using ((ht.inv_tendsto_atTop.pow 2).add ht.inv_tendsto_atTop).mul_const (‖f‖ ^ 2)

/-- The literal compact-core regularization defect is the resolvent of its actual signed output. -/
theorem vectorConnectionRegularizationH1_core_error (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (T : SmoothCcTensor g 1 0) :
    vectorConnectionRegularizationH1 g r hr (smoothToTensorH1Compl g 1 0 ⟨T⟩) -
      smoothToTensorH1Compl g 1 0 ⟨T⟩ =
      -vectorConnectionResolventH1 g r hr
        (vectorWeakConnectionCoreOutput g T : TensorL2 1 0 g) := by
  apply vectorH1ToTensorL2_injective g
  rw [map_sub, map_neg, vectorConnectionRegularizationH1_inclusion,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  have h := vectorConnectionResolvent_core g r hr T
  rw [map_add, map_smul] at h
  change r • vectorConnectionResolvent g r hr T - (T : TensorL2 1 0 g) =
    -vectorConnectionResolvent g r hr (vectorWeakConnectionCoreOutput g T)
  have h' := congrArg (fun v : TensorL2 1 0 g =>
    r • vectorConnectionResolvent g r hr T - v) h
  have he : r • vectorConnectionResolvent g r hr T -
      (vectorConnectionResolvent g r hr (vectorWeakConnectionCoreOutput g T) +
        r • vectorConnectionResolvent g r hr T) =
      -vectorConnectionResolvent g r hr (vectorWeakConnectionCoreOutput g T) := by abel
  exact h'.symm.trans he

/-- Every whole positive-shift sequence tending to infinity recovers every native H¹ element. -/
theorem vectorConnectionRegularizationH1_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop)
    (a : TensorH1Compl g 1 0) :
    Tendsto (fun n => vectorConnectionRegularizationH1 g (r n) (hr n) a) atTop (𝓝 a) := by
  have he := bounded_equicontinuous (fun n => vectorConnectionRegularizationH1 g (r n) (hr n))
    (fun n x => (vectorConnectionRegularizationH1_contract g (r n) (hr n) x).2)
  refine (denseRange_compactTangentTensorH1 g).induction_on a
    (he.isClosed_setOfPred_tendsto continuous_id) ?_
  intro U
  change Tendsto (fun n => vectorConnectionRegularizationH1 g (r n) (hr n)
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) atTop
    (𝓝 (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [vectorConnectionRegularizationH1_core_error, norm_neg, norm_zero] using
    (resolvent_h1_zero g r hr ht
      (vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g U))).norm

/-- The whole same sequence also converges in the actual covariant-gradient L² space. -/
theorem vectorConnectionRegularization_covGrad_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop)
    (a : TensorH1Compl g 1 0) :
    Tendsto (fun n => tensorCovGradL2Compl g 1 0
      (vectorConnectionRegularizationH1 g (r n) (hr n) a)) atTop
      (𝓝 (tensorCovGradL2Compl g 1 0 a)) :=
  (tensorCovGradL2Compl g 1 0).continuous.continuousAt.tendsto.comp
    (vectorConnectionRegularizationH1_tendsto g r hr ht a)

/-- The same contractions recover every true-L² vector along the whole positive-shift sequence. -/
theorem vectorConnectionRegularization_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop)
    (f : TensorL2 1 0 g) :
    Tendsto (fun n => vectorConnectionRegularization g (r n) (hr n) f) atTop (𝓝 f) := by
  have he := bounded_equicontinuous (fun n => vectorConnectionRegularization g (r n) (hr n))
    (fun n => vectorConnectionRegularization_contract g (r n) (hr n))
  refine (denseRange_vectorH1ToTensorL2 g).induction_on f
    (he.isClosed_setOfPred_tendsto continuous_id) ?_
  intro a
  simpa only [Function.comp_def, vectorConnectionRegularizationH1_inclusion] using
    (TensorH1ComplToTensorL2 g 1 0).continuous.continuousAt.tendsto.comp
      (vectorConnectionRegularizationH1_tendsto g r hr ht a)

/-- Every actual operator graph point is recovered by the same regularization and bounded output. -/
theorem vectorConnectionRegularization_graph_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop)
    (z : (vectorWeakConnectionLaplacian g).domain) :
    Tendsto (fun n => (vectorConnectionRegularization g (r n) (hr n) (z : TensorL2 1 0 g),
      vectorConnectionYosida g (r n) (hr n) (z : TensorL2 1 0 g))) atTop
      (𝓝 ((z : TensorL2 1 0 g),vectorWeakConnectionLaplacian g z)) := by
  simp only [vectorConnectionYosida_domain]
  exact (vectorConnectionRegularization_tendsto g r hr ht z).prodMk_nhds
    (vectorConnectionRegularization_tendsto g r hr ht (vectorWeakConnectionLaplacian g z))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
