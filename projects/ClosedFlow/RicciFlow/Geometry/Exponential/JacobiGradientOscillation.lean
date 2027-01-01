/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Gronwall
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame

/-! # A gradient along a radial Jacobi field

Along the intrinsic geodesic `γ(t) = exp_p(t u)`, let `J` be the Jacobi field with
`J(0) = 0` and `J'(0) = w`. If `|∇f| ≤ A`, `|∇²f| ≤ B` on `γ([0, 1])` and
`|Rm| ≤ R` there, with `κ = √n R |u|² ≤ 1`, then

`|df(J(1)) - df_p(w)| ≤ e (2 B |u| + A κ) |w|`.

The proof differentiates `u(t) = g(∇f, J)` twice along `γ`:
`u' = ∇²f(γ', J) + g(∇f, J')` and `(g(∇f, J'))' = ∇²f(γ', J') + g(∇f, J'')`, with
`|J|, |J'| ≤ e |w|` and `|J''| ≤ κ |J|` from the Jacobi equation.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace RicciFlow.Geometry.JacobiGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem inner_self_nonneg' (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  · exact (g.pos x v hv).le

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Pointwise Cauchy-Schwarz for the Hessian tensor. -/
theorem abs_hessFun_le (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (a b : TangentSpace I x) :
    |hessFun (I := I) g f x a b| ≤
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x)) *
        (Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b)) := by
  have h := Tensor0SBundle.abs_apply_le_norm0S (I := I) g x 2
    (hessTensorAt (I := I) g f x) (vec2 (I := I) a b)
  rw [hessTensorAt_apply] at h
  simpa [Fin.prod_univ_two, vec2] using h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
/-- A smooth curve in the tangent bundle has differentiable chart representatives. -/
theorem chartRepAt_diff_of_smooth_total
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M))) (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  have hsplit := Bundle.contMDiffAt_totalSpace.mp (hV t)
  have hnbd : ∀ᶠ s in 𝓝 t,
      γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    hsplit.1.continuousAt.preimage_mem_nhds
      ((Trivialization.open_baseSet _).mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  have heq : chartRepAt (I := I) γ V t =ᶠ[𝓝 t]
      (fun s => (trivializationAt E (TangentSpace I) (γ t)
        (TotalSpace.mk' E (γ s) (V s))).2) := by
    filter_upwards [hnbd] with s hs
    change (trivializationAt E (TangentSpace I) (γ t)).linearMapAt ℝ (γ s) (V s) = _
    rw [Trivialization.coe_linearMapAt_of_mem _ hs]
  exact (contMDiffAt_iff_contDiffAt.mp hsplit.2).differentiableAt
    (by simp) |>.congr_of_eventuallyEq heq

variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **Gradient along a radial Jacobi field.** With `γ(t) = exp_p(t u)` and the Jacobi
field `J` with `J(0) = 0`, `J'(0) = w`, bounds `|∇f| ≤ A`, `|∇²f| ≤ B` on `γ([0, 1])` and
`|Rm| ≤ R` along the ray, with `κ = √n R |u|² ≤ 1`, give
`|df(J(1)) - df_p(w)| ≤ e (2 B |u| + A κ) |w|`. -/
theorem intrinsicJacobi_gradient_endpoint_sub_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hRm : IntrinsicRm04Bound (I := I) g hEnorm p u R)
    (hκ : Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * R * g.inner p u u ≤ 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
        (gradFun (I := I) g f (intrinsicGeodesic (I := I) g hEnorm p u t))
        (gradFun (I := I) g f (intrinsicGeodesic (I := I) g hEnorm p u t))) ≤ A)
    (hhess : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u t) 2
        (hessTensorAt (I := I) g f (intrinsicGeodesic (I := I) g hEnorm p u t))) ≤ B) :
    |@id ℝ (mfderiv I 𝓘(ℝ, ℝ) f (intrinsicGeodesic (I := I) g hEnorm p u 1)
        (intrinsicJacobi (I := I) g hEnorm p u w 1)) - @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p w)| ≤
      Real.exp 1 * (2 * B * Real.sqrt (g.inner p u u) +
        A * (Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * R * g.inner p u u)) *
        Real.sqrt (g.inner p w w) := by
  classical
  set γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u with hγdef
  set J : ∀ t : ℝ, TangentSpace I (γ t) := intrinsicJacobi (I := I) g hEnorm p u w with hJdef
  set κ : ℝ := Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * R * g.inner p u u
    with hκdef
  set c : ℝ := Real.sqrt (g.inner p u u) with hcdef
  set m : ℝ := Real.sqrt (g.inner p w w) with hmdef
  set D : ∀ t : ℝ, TangentSpace I (γ t) := fun s => covDerivAlong (I := I) g γ J s with hDdef
  set Z : ∀ t : ℝ, TangentSpace I (γ t) := fun s => gradFun (I := I) g f (γ s) with hZdef
  have hκ0 : 0 ≤ κ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR) (inner_self_nonneg' g p u)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hγ0 : γ 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p u
  have hγInf : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ := hγInf.of_le ENat.LEInfty.out
  have hγ1 : ∀ t : ℝ, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    fun t => hγInf.contMDiffAt.of_le (by norm_num)
  obtain ⟨basis, hON0⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ 0)
  obtain ⟨F, _hF0, hFdiff, hFpar, hFON⟩ :=
    exists_parallel_frame (I := I) g γ (N := 2) (by norm_num) hγ2 zero_lt_one basis hON0
  have hcard : ∀ t : ℝ,
      Fintype.card (Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) =
        Module.finrank ℝ (TangentSpace I (γ t)) := by
    intro t
    simp only [Fintype.card_fin]
    rfl
  have hfin : Module.finrank ℝ (TangentSpace I (γ 0)) ≠ 0 := by
    rw [show Module.finrank ℝ (TangentSpace I (γ 0)) = Module.finrank ℝ E from rfl]
    exact NeZero.out
  let : Nonempty (Fin (Module.finrank ℝ (TangentSpace I (γ 0)))) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hfin)
  have hJdiff : ∀ t : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t :=
    fun t => (intrinsicJacobi_diff (I := I) g hEnorm p u w t).1
  have hDdiff : ∀ t : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ D t) t :=
    fun t => (intrinsicJacobi_diff (I := I) g hEnorm p u w t).2
  have hJ0 : J 0 = 0 := by
    simpa only [J] using intrinsicJacobi_zero (I := I) g hEnorm p u w
  have hD0 : D 0 = w := by
    have hγeq : γ = fun t ↦ intrinsicGeodesic (I := I) g hEnorm p u t := rfl
    have hJeq : J = fun t ↦ intrinsicJacobi (I := I) g hEnorm p u w t := rfl
    change covDerivAlong (I := I) g γ J 0 = w
    rw [hγeq, hJeq]
    exact intrinsic_jacobi_d0 (I := I) g hEnorm p (u : E) (w : E)
  have hODE := intrinsicJacobi_ode (I := I) g hEnorm p u w hR hRm
  have hODE' : ∀ t ∈ Ico (0 : ℝ) 1,
      Real.sqrt (g.inner (γ t) (covDerivAlong (I := I) g γ D t)
        (covDerivAlong (I := I) g γ D t)) ≤ κ * Real.sqrt (g.inner (γ t) (J t) (J t)) + 0 := by
    intro t ht
    have h := Real.sqrt_le_sqrt (hODE t ht)
    rw [Real.sqrt_mul' _ (inner_self_nonneg' g _ _), Real.sqrt_sq hκ0] at h
    simpa only [add_zero] using h
  have hpair := covGronwall_pair_at (I := I) g γ (K := κ) (eps := 0) (delta := m) (b := 1)
    (fun t _ => hγ1 t) hcard F J hκ0 le_rfl zero_le_one hFpar hFON hFdiff
    (fun t _ => hJdiff t) (fun t _ => hDdiff t) hODE'
    (by rw [hJ0]; simp [hm0]) (by
      change Real.sqrt (g.inner (γ 0) (D 0) (D 0)) ≤ m
      rw [hD0, hγ0])
  have hgron : ∀ t ∈ Icc (0 : ℝ) 1, gronwallBound m (max κ 1) 0 t ≤ Real.exp 1 * m := by
    intro t ht
    rw [gronwallBound_ε0, max_eq_right hκ, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) hm0
  have hJb : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (g.inner (γ t) (J t) (J t)) ≤ Real.exp 1 * m :=
    fun t ht => (hpair.1 t ht).trans (hgron t ht)
  have hDb : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (g.inner (γ t) (D t) (D t)) ≤ Real.exp 1 * m :=
    fun t ht => (hpair.2 t ht).trans (hgron t ht)
  have hD2b : ∀ t ∈ Ico (0 : ℝ) 1,
      Real.sqrt (g.inner (γ t) (covDerivAlong (I := I) g γ D t)
        (covDerivAlong (I := I) g γ D t)) ≤ κ * (Real.exp 1 * m) := by
    intro t ht
    have h := hODE' t ht
    rw [add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hJb t (Ico_subset_Icc_self ht)) hκ0)
  -- the gradient along the curve
  have hgradSmooth := gradFun_contMDiff_total_section (I := I) g hf
  have hZsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (Z t) : TangentBundle I M)) :=
    hgradSmooth.comp hγInf
  have hZdiff : ∀ t : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ Z t) t :=
    chartRepAt_diff_of_smooth_total γ Z hZsmooth
  have hZcov : ∀ t : ℝ, ∀ X : TangentSpace I (γ t),
      g.inner (γ t) (covDerivAlong (I := I) g γ Z t) X =
        hessFun (I := I) g f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) X := by
    intro t X
    have h := covDerivAlong_restrict_eq_leviCivita (I := I) g γ
      (fun b => gradFun (I := I) g f b) t hγInf
      ((hgradSmooth (γ t)).mdifferentiableAt (by simp))
    rw [h, hessFun_eq_cov_grad (I := I) g hf]
    rfl
  have hspeed : ∀ t : ℝ,
      Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) = c := by
    intro t
    rw [intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t]
  have hHessb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X : TangentSpace I (γ t),
      |g.inner (γ t) (covDerivAlong (I := I) g γ Z t) X| ≤
        B * c * Real.sqrt (g.inner (γ t) X X) := by
    intro t ht X
    rw [hZcov t X]
    refine (abs_hessFun_le g f (γ t) _ X).trans ?_
    rw [hspeed t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hhess t ht) hc0)
      (Real.sqrt_nonneg _)
  -- the two scalar functions
  set a : ℝ → ℝ := fun s => g.inner (γ s) (covDerivAlong (I := I) g γ Z s) (J s) with hadef
  set b : ℝ → ℝ := fun s => g.inner (γ s) (Z s) (D s) with hbdef
  set b' : ℝ → ℝ := fun s => g.inner (γ s) (covDerivAlong (I := I) g γ Z s) (D s) +
    g.inner (γ s) (Z s) (covDerivAlong (I := I) g γ D s) with hb'def
  set U : ℝ → ℝ := fun s => g.inner (γ s) (Z s) (J s) with hUdef
  have hU : ∀ t : ℝ, HasDerivAt U (a t + b t) t := fun t =>
    inner_deriv_at (I := I) (n := 1) le_rfl g γ Z J t (hγ1 t) (hZdiff t) (hJdiff t)
  have hb : ∀ t : ℝ, HasDerivAt b (b' t) t := fun t =>
    inner_deriv_at (I := I) (n := 1) le_rfl g γ Z D t (hγ1 t) (hZdiff t) (hDdiff t)
  have hab : ∀ t ∈ Icc (0 : ℝ) 1, |a t| ≤ B * c * (Real.exp 1 * m) := fun t ht =>
    (hHessb t ht (J t)).trans
      (mul_le_mul_of_nonneg_left (hJb t ht) (mul_nonneg hB hc0))
  have hb'b : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖b' t‖ ≤ B * c * (Real.exp 1 * m) + A * (κ * (Real.exp 1 * m)) := by
    intro t ht
    have htI := Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hHessb t htI (D t)).trans
        (mul_le_mul_of_nonneg_left (hDb t htI) (mul_nonneg hB hc0))
    · refine (abs_inner_le_sqrt_mul_sqrt (I := I) g (γ t) _ _).trans ?_
      exact mul_le_mul (hgrad t htI) (hD2b t ht) (Real.sqrt_nonneg _) hA
  have hbMVT := norm_image_sub_le_of_norm_deriv_le_segment' (f := b) (f' := b')
    (fun t _ => (hb t).hasDerivWithinAt) hb'b
  set Cb : ℝ := B * c * (Real.exp 1 * m) + A * (κ * (Real.exp 1 * m)) with hCbdef
  have hCb0 : 0 ≤ Cb := by positivity
  set φ : ℝ → ℝ := fun s => U s - s * b 0 with hφdef
  have hφ : ∀ t : ℝ, HasDerivAt φ (a t + b t - b 0) t := by
    intro t
    have h := (hU t).sub ((hasDerivAt_id' t).mul_const (b 0))
    rw [one_mul] at h
    exact h
  have hφb : ∀ t ∈ Ico (0 : ℝ) 1, ‖a t + b t - b 0‖ ≤ B * c * (Real.exp 1 * m) + Cb := by
    intro t ht
    have htI := Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs, add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hab t htI) ?_)
    have h := hbMVT t htI
    rw [Real.norm_eq_abs, sub_zero] at h
    refine h.trans ?_
    calc Cb * t ≤ Cb * 1 := mul_le_mul_of_nonneg_left ht.2.le hCb0
      _ = Cb := mul_one Cb
  have hφMVT := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ)
    (fun t _ => (hφ t).hasDerivWithinAt) hφb 1 ⟨zero_le_one, le_rfl⟩
  have hU0 : U 0 = 0 := by
    change g.inner (γ 0) (Z 0) (J 0) = 0
    rw [hJ0]
    exact map_zero _
  have hU1 : U 1 = @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f (γ 1) (J 1)) :=
    inner_gradFun (I := I) g f (γ 1) (J 1)
  have hb0 : b 0 = @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p w) := by
    change g.inner (γ 0) (gradFun (I := I) g f (γ 0)) (D 0) = _
    rw [inner_gradFun, hD0, hγ0]
    rfl
  have hφ10 : φ 1 - φ 0 = @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f (γ 1) (J 1)) -
      @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p w) := by
    simp only [φ, hU0, hU1, hb0]
    ring
  rw [hφ10, Real.norm_eq_abs, sub_zero, mul_one] at hφMVT
  refine hφMVT.trans (le_of_eq ?_)
  simp only [Cb]
  ring

end RicciFlow.Geometry.JacobiGradient
