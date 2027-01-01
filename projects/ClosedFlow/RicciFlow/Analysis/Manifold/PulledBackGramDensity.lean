/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.PulledBackMeasureTests
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Gram convergence gives parametric density convergence

Proof of the generic child `ChartGramParamDensityStatement` (`PulledBackMeasureTests.lean`):
if the pulled back metrics `gᵢ(d(Fᵢ ∘ c⁻¹) v, d(Fᵢ ∘ c⁻¹) w)` converge to
`g₀(dc⁻¹ v, dc⁻¹ w)` uniformly for `y` in a compact `K ⊆ c.target` and `‖v‖, ‖w‖ ≤ 1`, then
`√det((Fᵢ ∘ c⁻¹ ∘ e)^* gᵢ) → √det((c⁻¹)^* g₀) ∘ e` uniformly on `e⁻¹ K`.

* `mfderiv_comp_comp_equiv`: `d(G ∘ e)_z v = dG_{e z}(e v)` for a continuous linear
  equivalence `e`, also where `G` is not differentiable (both sides vanish);
* the Gram matrix of `Fᵢ ∘ c⁻¹ ∘ e` is the Gram matrix of `Fᵢ ∘ c⁻¹` on the model basis of `E'`,
  reindexed (`modelEquiv_basis`), and has the same determinant;
* bilinearity turns convergence on unit vectors into convergence of the Gram entries;
* `paramGramMatrix_chart_symm_eq`: the Gram matrix of `c⁻¹` is the chart Gram matrix of `g₀`,
  continuous on the chart target;
* `tendstoUniformlyOn_sqrt_det`: `√det` is uniformly continuous on a compact neighbourhood of
  the values of the limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Manifold.ParamDensityTransfer
open scoped Manifold ContDiff

universe uE uE' uN uM

namespace RicciFlow.Analysis.Manifold.PulledBackTests

/-- **Multiplication by a constant preserves uniform convergence.** -/
theorem tendstoUniformlyOn_const_mul {α : Type*} {T : Set α} {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (c : ℝ) (h : TendstoUniformlyOn f f₀ atTop T) :
    TendstoUniformlyOn (fun i x => c * f i x) (fun x => c * f₀ x) atTop T := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [h (ε / (|c| + 1)) (div_pos hε hc)] with i hi x hx
  have h1 := hi x hx
  rw [Real.dist_eq] at h1 ⊢
  rw [← mul_sub, abs_mul]
  calc |c| * |f₀ x - f i x| ≤ |c| * (ε / (|c| + 1)) :=
        mul_le_mul_of_nonneg_left h1.le (abs_nonneg c)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hc]
        nlinarith [abs_nonneg c]

/-- **Uniform convergence of `√det`.** If the entries of `d × d` matrices `Aᵢ(y)` converge
uniformly on a compact `K` to entries continuous on `K`, then `√det Aᵢ → √det A₀` uniformly
on `K`. -/
theorem tendstoUniformlyOn_sqrt_det {α : Type*} [TopologicalSpace α] {d : ℕ} {K : Set α}
    (hK : IsCompact K) {A : ℕ → α → Matrix (Fin d) (Fin d) ℝ} {A₀ : α → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ k l, TendstoUniformlyOn (fun i y => A i y k l) (fun y => A₀ y k l) atTop K)
    (hA₀ : ∀ k l, ContinuousOn (fun y => A₀ y k l) K) :
    TendstoUniformlyOn (fun i y => Real.sqrt (A i y).det) (fun y => Real.sqrt (A₀ y).det)
      atTop K := by
  let V : ℕ → α → (Fin d → Fin d → ℝ) := fun i y k l => A i y k l
  let V₀ : α → (Fin d → Fin d → ℝ) := fun y k l => A₀ y k l
  let Φ : (Fin d → Fin d → ℝ) → ℝ := fun B => Real.sqrt (Matrix.of B).det
  have hΦ : Continuous Φ :=
    (Continuous.matrix_det (A := fun B : Fin d → Fin d → ℝ => Matrix.of B) continuous_id).sqrt
  have hV₀ : ContinuousOn V₀ K := continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => hA₀ k l
  have hV : TendstoUniformlyOn V V₀ atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hall : ∀ᶠ i in atTop, ∀ k l, ∀ y ∈ K, dist (A₀ y k l) (A i y k l) < ε :=
      eventually_all.2 fun k => eventually_all.2 fun l =>
        Metric.tendstoUniformlyOn_iff.1 (hA k l) ε hε
    filter_upwards [hall] with i hi y hy
    exact (dist_pi_lt_iff hε).2 fun k => (dist_pi_lt_iff hε).2 fun l => hi k l y hy
  have hS : IsCompact (Metric.cthickening 1 (V₀ '' K)) :=
    (hK.image_of_continuousOn hV₀).cthickening
  have hev : ∀ᶠ i in atTop, ∀ y ∈ K, V i y ∈ Metric.cthickening 1 (V₀ '' K) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hV 1 one_pos] with i hi y hy
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨y, hy, rfl⟩
      (by rw [dist_comm]; exact (hi y hy).le)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hev
    (fun y hy => Metric.self_subset_cthickening _ ⟨y, hy, rfl⟩)
    (hS.uniformContinuousOn_of_continuous hΦ.continuousOn) hV

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {Q : Type*}
  {P : Type*} [TopologicalSpace P] [ChartedSpace EP P]

/-- **The chain rule through a continuous linear equivalence**, everywhere:
`d(Fm ∘ cs ∘ e)_z v = d(Fm ∘ cs)_{e z}(e v)` (both sides vanish where `Fm ∘ cs` is not
differentiable). -/
theorem mfderiv_comp_comp_equiv (Fm : Q → P) (cs : E' → Q) (e : E ≃L[ℝ] E') (z v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EP) (Fm ∘ cs ∘ e) z v =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, EP) (Fm ∘ cs) (e z) (e v) := by
  have key : ∀ G : E' → P, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EP) (G ∘ e) z v =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, EP) G (e z) (e v) := by
    intro G
    by_cases hG : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, EP) G (e z)
    · rw [mfderiv_comp z hG e.mdifferentiableAt, e.mfderiv_eq]
      rfl
    · have hGe : ¬ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EP) (G ∘ e) z := by
        intro h
        apply hG
        have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EP) (G ∘ e) (e.symm (e z)) := by
          rwa [e.symm_apply_apply]
        have h2 := h1.comp (e z) e.symm.mdifferentiableAt
        have h3 : (G ∘ e) ∘ e.symm = G := by
          funext x
          simp
        rwa [h3] at h2
      simp only [mfderiv_zero_of_not_mdifferentiableAt hG,
        mfderiv_zero_of_not_mdifferentiableAt hGe]
      rfl
  exact key (Fm ∘ cs)

end Chart

section Gram

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]

/-- **The Gram matrix of an inverse chart is the chart Gram matrix.** -/
theorem paramGramMatrix_chart_symm_eq (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E') N) (x₀ : N)
    {y : E'} (hy : y ∈ (chartAt E' x₀).target) :
    paramGramMatrix (I := 𝓘(ℝ, E')) g₀ (chartAt E' x₀).symm y =
      Tensor.Coordinates.chartGramMatrix g₀ x₀ ((chartAt E' x₀).symm y) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' x₀).symm y :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt E' x₀).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hy' : (chartAt E' x₀).symm y ∈
      (trivializationAt E' (TangentSpace 𝓘(ℝ, E')) x₀).baseSet := by
    rw [Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source (I := 𝓘(ℝ, E'))]
    exact (chartAt E' x₀).map_target hy
  have hev : (fun z : E' => extChartAt 𝓘(ℝ, E') x₀ ((chartAt E' x₀).symm z)) =ᶠ[𝓝 y] id := by
    filter_upwards [(chartAt E' x₀).open_target.mem_nhds hy] with z hz
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
      (chartAt E' x₀).right_inv hz]
  rw [paramGramMatrix_eq_mul g₀ _ hmd x₀ hy', hev.fderiv_eq, fderiv_id,
    ContinuousLinearMap.coe_id, LinearMap.toMatrix_id, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]

end Gram

/-- Rescaling both arguments of a bilinear form after a linear map. -/
theorem bilin_scale_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (b : W →L[ℝ] W →L[ℝ] ℝ) (D : V →L[ℝ] W)
    (u w : V) {s : ℝ} (hss : s * s ≠ 0) :
    (s * s)⁻¹ * b (D (s • u)) (D (s • w)) = b (D u) (D w) := by
  have h1 : s * s * (s * s)⁻¹ = 1 := mul_inv_cancel₀ hss
  simp only [map_smul, smul_apply, smul_eq_mul]
  linear_combination b (D u) (D w) * h1

/-- **The Gram child is true.** -/
theorem chartGramParamDensity : ChartGramParamDensityStatement.{uE, uE', uN, uM} := by
  intro E _ _ _ E' _ _ _ N _ _ _ M _ _ _ hd g F g₀ x₀ K hKt hK hconv
  let B : ℕ → E' → Matrix (Fin (Module.finrank ℝ E')) (Fin (Module.finrank ℝ E')) ℝ :=
    fun i y => Matrix.of fun k l => (g i).inner (F i ((chartAt E' x₀).symm y))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (F i ∘ (chartAt E' x₀).symm) y
        (Tensor.Coordinates.chartModelBasis E' k))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (F i ∘ (chartAt E' x₀).symm) y
        (Tensor.Coordinates.chartModelBasis E' l))
  -- the Gram matrices of the approximants
  have hgram : ∀ i z, paramGramMatrix (I := 𝓘(ℝ, E)) (g i)
      (F i ∘ (chartAt E' x₀).symm ∘ modelEquiv hd) z =
      (B i (modelEquiv hd z)).submatrix (finCongr hd) (finCongr hd) := by
    intro i z
    ext k l
    simp only [paramGramMatrix_apply, Matrix.submatrix_apply, B, Matrix.of_apply,
      Function.comp_apply]
    rw [mfderiv_comp_comp_equiv, mfderiv_comp_comp_equiv, modelEquiv_basis, modelEquiv_basis]
  -- convergence of the entries
  have hentry : ∀ k l, TendstoUniformlyOn (fun i y => B i y k l)
      (fun y => paramGramMatrix (I := 𝓘(ℝ, E')) g₀ (chartAt E' x₀).symm y k l) atTop K := by
    intro k l
    have hv := norm_nonneg (Tensor.Coordinates.chartModelBasis E' k)
    have hw := norm_nonneg (Tensor.Coordinates.chartModelBasis E' l)
    set s : ℝ := (‖Tensor.Coordinates.chartModelBasis E' k‖ +
      ‖Tensor.Coordinates.chartModelBasis E' l‖ + 1)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hss : s * s ≠ 0 := by positivity
    have hsv : s • Tensor.Coordinates.chartModelBasis E' k ∈ Metric.closedBall (0 : E') 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le, hs,
        inv_mul_le_iff₀ (by positivity)]
      linarith
    have hsw : s • Tensor.Coordinates.chartModelBasis E' l ∈ Metric.closedBall (0 : E') 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le, hs,
        inv_mul_le_iff₀ (by positivity)]
      linarith
    have hc := (hconv.comp fun y => (y, s • Tensor.Coordinates.chartModelBasis E' k,
      s • Tensor.Coordinates.chartModelBasis E' l)).mono (s' := K)
      fun y hy => ⟨hy, hsv, hsw⟩
    have hc2 := tendstoUniformlyOn_const_mul ((s * s)⁻¹) hc
    refine (hc2.congr (Eventually.of_forall fun i y _ => ?_)).congr_right fun y _ => ?_
    · exact bilin_scale_eq _ _ _ _ hss
    · simp only [paramGramMatrix_apply]
      exact bilin_scale_eq _ _ _ _ hss
  -- continuity of the limit entries
  have hcont : ∀ k l, ContinuousOn
      (fun y => paramGramMatrix (I := 𝓘(ℝ, E')) g₀ (chartAt E' x₀).symm y k l) K := by
    intro k l
    have hc : ContinuousOn (fun y => Tensor.Coordinates.chartGramMatrix g₀ x₀
        ((chartAt E' x₀).symm y) k l) (chartAt E' x₀).target :=
      (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn g₀ x₀ k l).continuousOn.comp
        (chartAt E' x₀).continuousOn_symm fun y hy => by
          rw [Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source (I := 𝓘(ℝ, E'))]
          exact (chartAt E' x₀).map_target hy
    exact (hc.mono hKt).congr fun y hy => by
      simp only [paramGramMatrix_chart_symm_eq g₀ x₀ (hKt hy)]
  have h5 := (tendstoUniformlyOn_sqrt_det hK hentry hcont).comp (modelEquiv hd)
  refine h5.congr (Eventually.of_forall fun i z _ => ?_)
  simp only [Function.comp_apply, paramDensity_apply, hgram i z, Matrix.det_submatrix_equiv_self]

end RicciFlow.Analysis.Manifold.PulledBackTests
