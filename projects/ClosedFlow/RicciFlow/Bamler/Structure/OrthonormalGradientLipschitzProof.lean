/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildren
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Child (αL): orthonormal gradients make `ȳ` `1`-Lipschitz

Proof of the frozen `OrthonormalGradientLipschitzStatement`
(`CentredLimitFlatTranslationSliceChildren.lean`).

For `u = ȳ(x') - ȳ(x) ≠ 0` put `c = u / |u|` and `f = c₀ y₀ + c₁ y₁`. Then
`f(x') - f(x) = |u|` and `df(v) = g(c₀ ∇y₀ + c₁ ∇y₁, v)`, so by Cauchy–Schwarz and
orthonormality `|df(v)| ≤ |v|_g`. For every `C¹` path `γ` from `x` to `x'` on `[0, 1]` the mean
value bound along curves (`ofReal_abs_sub_le_mul_pathELength'`) gives `|u| ≤ length(γ)`; the
infimum over paths (`Manifold.exists_lt_of_riemannianEDist_lt`) is `d_g(x, x')`. No completeness
or connectedness of `g` is used; if no `C¹` path exists, `d_g = ⊤`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun)
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe u

section Curve

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Mean value along a curve** (a copy of `Collapse.ofReal_abs_sub_le_mul_pathELength`, kept
local to avoid importing the collapse library). If `f` is differentiable along a `C¹` curve `γ`
on `[0, 1]` and `|df(v)| ≤ L |v|_h` there (`L > 0`), then
`|f(γ 1) − f(γ 0)| ≤ L · length_h γ`. -/
private theorem ofReal_abs_sub_le_mul_pathELength' (h : SmoothRiemannianMetric I M) {f : M → ℝ}
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) {L : ℝ}
    (hL : 0 < L)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      |mvfderiv I f (γ t) v| ≤ L * Real.sqrt (h.inner (γ t) v v)) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
    ENNReal.ofReal |f (γ 1) - f (γ 0)| ≤ ENNReal.ofReal L * pathELength I γ 0 1 := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  have henorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (h.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  have hL0 : ENNReal.ofReal L ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hL
  rcases eq_or_ne (pathELength I γ 0 1) ⊤ with hLtop | hLtop
  · rw [hLtop, ENNReal.mul_top hL0]
    exact le_top
  have hLform :
      pathELength I γ 0 1 = ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ :=
    pathELength_eq_lintegral_mfderiv_Ioo
  have hucont : ContinuousOn (fun t : ℝ => f (γ t)) (Icc 0 1) := fun t ht =>
    ((hf t ht).continuousAt).comp_continuousWithinAt (hγ.continuousOn t ht)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (γ s))
      (mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((hγ.mdifferentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).mdifferentiableAt hmem
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t) := hf t (Ioo_subset_Icc_self ht)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => f (γ s)) t :=
      hfd.comp t hγd
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => f (γ s)) t :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hval : deriv (fun s : ℝ => f (γ s)) t =
        mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
      have h := mfderiv_comp t hfd hγd
      rw [mfderiv_eq_fderiv] at h
      have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
        (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
    have := hdiff.hasDerivAt
    rwa [hval] at this
  have hderivval : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun s : ℝ => f (γ s)) t =
      mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := fun t ht => (hderiv t ht).deriv
  have hbdd : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| ≤
      ENNReal.ofReal L * pathELength I γ 0 1 := by
    rw [hLform, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
    filter_upwards with t ht
    rw [hderivval t ht, henorm, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (hbound t ht _)
  have hfin : ENNReal.ofReal L * pathELength I γ 0 1 < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLtop.lt_top
  have hint : MeasureTheory.IntegrableOn (deriv fun s : ℝ => f (γ s)) (Ioo (0 : ℝ) 1) := by
    refine ⟨(measurable_deriv (fun s : ℝ => f (γ s))).aestronglyMeasurable.restrict, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv (fun s : ℝ => f (γ s)) t‖ₑ
        = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
          refine MeasureTheory.lintegral_congr fun t => ?_
          rw [Real.enorm_eq_ofReal_abs]
      _ ≤ _ := hbdd
      _ < ⊤ := hfin
  have hIint : IntervalIntegrable (deriv fun s : ℝ => f (γ s)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hint
  have hderivWithin : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (γ s))
      (deriv (fun s : ℝ => f (γ s)) t) (Ioi t) t := by
    intro t ht
    have h1 := (hderiv t ht).hasDerivWithinAt (s := Ioi t)
    rwa [← hderivval t ht] at h1
  have hftc : ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f (γ s)) t = f (γ 1) - f (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hucont
      hderivWithin hIint
  have habs :
      |f (γ 1) - f (γ 0)| ≤ ∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hconv : ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint.abs
      (Filter.Eventually.of_forall fun t => abs_nonneg _)
  calc ENNReal.ofReal |f (γ 1) - f (γ 0)|
      ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) :=
        ENNReal.ofReal_le_ofReal habs
    _ = _ := hconv
    _ ≤ _ := hbdd

end Curve

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Child (αL), proved**: orthonormal gradients make `ȳ = (y₀, y₁)` `1`-Lipschitz for the
Riemannian distance. -/
theorem orthonormalGradientLipschitz : OrthonormalGradientLipschitzStatement.{u} := by
  intro d _ M _ _ _ _ g yS hyS horth x x'
  set δ : Fin 2 → ℝ := fun a => yS a x' - yS a x with hδ
  set N : ℝ := Real.sqrt (δ 0 ^ 2 + δ 1 ^ 2) with hN
  have hedist : edist (windowVec yS x) (windowVec yS x') = ENNReal.ofReal N := by
    rw [edist_comm, edist_dist, dist_eq_norm]
    congr 1
    simp [EuclideanSpace.norm_eq, windowVec, Fin.sum_univ_two, δ, N]
  rw [hedist]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (δ 0 ^ 2 + δ 1 ^ 2)) with hN0 | hNpos
  · rw [← hN] at hN0
    rw [← hN0, ENNReal.ofReal_zero]
    exact bot_le
  rw [← hN] at hNpos
  have hNsq : N ^ 2 = δ 0 ^ 2 + δ 1 ^ 2 := Real.sq_sqrt (by positivity)
  set c : Fin 2 → ℝ := fun a => δ a / N with hc
  have hcsq : c 0 ^ 2 + c 1 ^ 2 = 1 := by
    simp only [c, div_pow]
    field_simp
    linarith
  let f : M → ℝ := c 0 • yS 0 + c 1 • yS 1
  have hfx : f x' - f x = N := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp
    simp only [δ] at hNsq ⊢
    nlinarith [hNsq]
  have hmf : ∀ (z : M) (v : TangentSpace (𝓡 d) z), mvfderiv (𝓡 d) f z v =
      c 0 * mvfderiv (𝓡 d) (yS 0) z v + c 1 * mvfderiv (𝓡 d) (yS 1) z v := by
    intro z v
    have h0 := (((hyS 0) z).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (c 0)
    have h1 := (((hyS 1) z).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (c 1)
    change @Eq ℝ (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (c 0 • yS 0 + c 1 • yS 1) z v) _
    rw [(h0.add h1).mfderiv]
    rfl
  have hfd : ∀ z : M, MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) f z := fun z =>
    ((((hyS 0) z).mdifferentiableAt (by simp)).const_smul (c 0)).add
      ((((hyS 1) z).mdifferentiableAt (by simp)).const_smul (c 1))
  have hdf : ∀ (z : M) (v : TangentSpace (𝓡 d) z),
      |mvfderiv (𝓡 d) f z v| ≤ 1 * Real.sqrt (g.inner z v v) := by
    intro z v
    let e₀ : TangentSpace (𝓡 d) z := gradientFun g (yS 0) z
    let e₁ : TangentSpace (𝓡 d) z := gradientFun g (yS 1) z
    have lin : ∀ (a b : ℝ) (p q w : TangentSpace (𝓡 d) z),
        g.inner z (a • p + b • q) w = a * g.inner z p w + b * g.inner z q w := by
      intro a b p q w
      rw [map_add, map_smul, map_smul]
      rfl
    have lin' : ∀ (a b : ℝ) (p q w : TangentSpace (𝓡 d) z),
        g.inner z w (a • p + b • q) = a * g.inner z w p + b * g.inner z w q := by
      intro a b p q w
      rw [map_add, map_smul, map_smul]
      rfl
    let G : TangentSpace (𝓡 d) z := c 0 • e₀ + c 1 • e₁
    have hGv : mvfderiv (𝓡 d) f z v = g.inner z G v := by
      have e0 : g.inner z e₀ v = mvfderiv (𝓡 d) (yS 0) z v := inner_gradientFun g (yS 0) z v
      have e1 : g.inner z e₁ v = mvfderiv (𝓡 d) (yS 1) z v := inner_gradientFun g (yS 1) z v
      rw [hmf z v, lin, e0, e1]
    have h00 : g.inner z e₀ e₀ = 1 := (horth 0 0 z).trans (by simp)
    have h01 : g.inner z e₀ e₁ = 0 := (horth 0 1 z).trans (by simp)
    have h10 : g.inner z e₁ e₀ = 0 := (horth 1 0 z).trans (by simp)
    have h11 : g.inner z e₁ e₁ = 1 := (horth 1 1 z).trans (by simp)
    have hGG : g.inner z G G = 1 := by
      simp only [G]
      rw [lin, lin', lin', h00, h01, h10, h11]
      linear_combination hcsq
    rw [hGv, one_mul]
    calc |g.inner z G v| ≤ Real.sqrt (g.inner z G G) * Real.sqrt (g.inner z v v) :=
          DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g z G v
      _ = Real.sqrt (g.inner z v v) := by rw [hGG, Real.sqrt_one, one_mul]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  let : RiemannianBundle (fun z : M => TangentSpace (𝓡 d) z) := ⟨g.toRiemannianMetric⟩
  have hr' : Manifold.riemannianEDist (𝓡 d) x x' < r := hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr'
  have hmv := ofReal_abs_sub_le_mul_pathELength' g hγ
    (fun t _ => hfd (γ t)) one_pos (fun t _ v => hdf (γ t) v)
  rw [hγ0, hγ1, hfx, abs_of_pos hNpos, ENNReal.ofReal_one, one_mul] at hmv
  exact hmv.trans hlen.le

end RicciFlow.Bamler.Structure
