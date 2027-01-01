/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.WeightedLaplacian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Anisotropy
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.NonnegativeModelCovers
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverCylinderClassification
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorNormedSpace
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciUpperBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A weighted proof of cylinder rigidity

We test the equation for the squared Ricci ratio on a complete shrinker.
Compactly supported tests first bound a truncated third moment of the potential,
then force two nonnegative terms to vanish. This supplies a rank-one point for
the round cylinder covering theorem of DifferentialGeometry. No compactness of
the soliton, curvature upper bound or a priori finiteness of a global energy is used.
-/
noncomputable section

open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.CylinderRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The profile equals one up to level one and zero from level two. -/
private def profile (s : ℝ) := Real.smoothTransition (2 - s)

private lemma profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private lemma profile_nonneg (s : ℝ) : 0 ≤ profile s := Real.smoothTransition.nonneg _

private lemma profile_le (s : ℝ) : profile s ≤ 1 := Real.smoothTransition.le_one _

private lemma profile_one {s : ℝ} (hs : s ≤ 1) : profile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma profile_zero {s : ℝ} (hs : 2 ≤ s) : profile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma profile_decreasing (s : ℝ) : deriv profile s ≤ 0 := by
  have h : Antitone profile := fun a b hab =>
    Real.smoothTransition.monotone (sub_le_sub_left hab 2)
  exact h.deriv_nonpos

private lemma profile_bound :
    ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 2, (deriv profile s) ^ 2 ≤ B := by
  have hc : Continuous (deriv profile) := profile_smooth.continuous_deriv (by simp)
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 2) hc.continuousOn
  exact ⟨c ^ 2, fun s hs => sq_le_sq' (abs_le.mp (Real.norm_eq_abs _ ▸ hc s hs)).1
    (abs_le.mp (Real.norm_eq_abs _ ▸ hc s hs)).2⟩

private def cut (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => profile (f x / t), by
    have h : ContMDiff I 𝓘(ℝ) ∞ (fun x => f x / t) := by
      simp only [div_eq_mul_inv]
      exact f.contMDiff.mul contMDiff_const
    exact profile_smooth.contMDiff.comp h⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private lemma cut_support {f : C^∞⟮I, M; ℝ⟯}
    (hp : IsProperMap (f : M → ℝ)) (hn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (cut f t : M → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hp.isCompact_preimage (isCompact_Icc (a := 0) (b := 2 * t)))
  intro x hx
  refine ⟨hn x, le_of_not_gt fun h => hx ?_⟩
  exact profile_zero ((le_div_iff₀ ht).mpr h.le)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private lemma cut_action (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tangentSectionAction X (cut f t) x =
      deriv profile (f x / t) / t * tangentSectionAction X f x := by
  let a : ℝ → ℝ := fun s => profile (s / t)
  have ha : HasDerivAt a (deriv profile (f x / t) / t) (f x) := by
    simpa only [div_eq_mul_inv, a, one_mul, Function.comp_def] using
      ((profile_smooth.differentiable (by simp) (f x / t)).hasDerivAt.comp (f x)
        ((hasDerivAt_id' (f x)).div_const t))
  change mfderiv I 𝓘(ℝ) (a ∘ (f : M → ℝ)) x (X x) =
    deriv profile (f x / t) / t * tangentSectionAction X f x
  rw [mfderiv_comp x ha.differentiableAt.mdifferentiableAt
    (f.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ha.hasFDerivAt.fderiv]
  exact mul_comm (tangentSectionAction X f x) (deriv profile (f x / t) / t)

/-- The density of the divergence of the weighted test field. -/
def flux (g : SmoothRiemannianMetric I M) (f w u : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  (w x * weightedLaplacian g f u x +
    tangentSectionAction (gradG g u) w x) * Real.exp (-f x)

omit [SigmaCompactSpace M] in
private lemma flux_cont (g : SmoothRiemannianMetric I M) (f w u : C^∞⟮I, M; ℝ⟯) :
    Continuous (flux g f w u) :=
  ((w.contMDiff.continuous.mul (weightedLaplacian_contMDiff g f u).continuous).add
    (tangentSectionAction_contMDiff (gradG g u) w.contMDiff).continuous).mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)

/-- Only the multiplier needs compact support. The function being tested can grow. -/
-- BEGIN READER compact_flux
theorem compact_flux (g : SmoothRiemannianMetric I M) (f w u : C^∞⟮I, M; ℝ⟯)
    (hw : HasCompactSupport (w : M → ℝ)) :
    Integrable (flux g f w u) (riemannianVolumeMeasure I M g) ∧
      ∫ x, flux g f w u x ∂riemannianVolumeMeasure I M g = 0 := by
  let V := gradG g u
  let e : M → ℝ := fun x => Real.exp (-f x)
  have he : ContMDiff I 𝓘(ℝ) ∞ e := Real.contDiff_exp.contMDiff.comp f.contMDiff.neg
  let X := smoothSmul (I := I) (e * (w : M → ℝ)) (he.mul w.contMDiff) V
  have hX : HasCompactSupport (X : ∀ x, TangentSpace I x) := by
    apply HasCompactSupport.of_support_subset_isCompact (hw : IsCompact (tsupport w))
    refine Subset.trans ?_ (subset_tsupport (w : M → ℝ))
    intro x hx
    by_contra h
    apply hx
    change (e x * w x) • V x = 0
    rw [Function.notMem_support.mp h, mul_zero, zero_smul]
  have eq : flux g f w u = divergenceG g X := by
    funext x
    have he' : tangentSectionAction V e x =
        -e x * tangentSectionAction V f x := by
      have hm := mfderiv_exp_neg_toLinearMap (I := I) (f := (f : M → ℝ))
        (f.contMDiff.mdifferentiableAt (x := x) (by simp))
      exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (V x)) hm
    unfold flux
    dsimp only [X]
    rw [divergence_g_smoothSmul, tangentSectionAction_mul V he w.contMDiff,
      he', tangentSectionAction_eq_inner_grad_g g f V]
    simp only [V, grad_g_apply, weightedLaplacian_apply, Pi.mul_apply, e]
    rw [← Δ_g_def g u x, g.symm x (gradFun g u x) (gradFun g f x)]
    ring
  rw [eq]
  exact ⟨Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (divergence_g_contMDiff g X).continuous (hasCompactSupport_divergence_g g hX),
    integral_divergence_eq_zero_of_hasCompactSupport g X hX⟩
-- END READER compact_flux

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  [IsManifold I ∞ M] in
private lemma cut_at (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M) :
    cut f t x = profile (f x / t) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
private lemma product_at (u v : C^∞⟮I, M; ℝ⟯) (x : M) : (u * v) x = u x * v x := rfl
omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private lemma action_mul (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u v : C^∞⟮I, M; ℝ⟯) (x : M) :
    tangentSectionAction X (u * v : C^∞⟮I, M; ℝ⟯) x =
      tangentSectionAction X u x * v x + u x * tangentSectionAction X v x :=
  tangentSectionAction_mul X u.contMDiff v.contMDiff x

omit [SigmaCompactSpace M] [T2Space M] in
private lemma action_grad (g : SmoothRiemannianMetric I M) (u v : C^∞⟮I, M; ℝ⟯) (x : M) :
    tangentSectionAction (gradG g u) v x =
      g.inner x (gradFun g u x) (gradFun g v x) := by
  rw [tangentSectionAction_eq_inner_grad_g g, grad_g_apply, grad_g_apply]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] in
private lemma positive (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.pos x v hv).le

private lemma moment_bound {s y a d : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hys : y ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : d ≤ 0) :
    (a * (s * s) * (3 / 2 - s) + (d * y * (s * s) + a * (y * s + s * y))) +
      a * s ^ 3 / 2 ≤ 256 * profile (s / 8) := by
  have h1 := mul_nonpos_of_nonpos_of_nonneg hd (show 0 ≤ y * s ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hys (show 0 ≤ a * s by positivity)
  suffices a * s ^ 2 * (7 - s) ≤ 512 * profile (s / 8) by linarith
  by_cases h : s ≤ 8
  · rw [profile_one (by linarith : s / 8 ≤ 1)]
    have h3 := mul_le_mul_of_nonneg_right ha' (sq_nonneg s)
    have h4 := mul_nonneg ha (pow_nonneg hs 3)
    nlinarith [sq_le_sq' (by linarith : -8 ≤ s) h]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      (mul_nonneg (by norm_num) (profile_nonneg _))

/-- Test the potential equation against a localized square of the potential.
The right side is a fixed compact integral, independent of the scale. -/
private lemma moment (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hp : IsProperMap (f : M → ℝ)) (hn : ∀ x, 0 ≤ f x)
    (hy : ∀ x, normGradSqFun g f x ≤ f x)
    (hl : ∀ x, weightedLaplacian g f f x = 3 / 2 - f x) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      (∫ x, cut f t x * f x ^ 3 * Real.exp (-f x) ∂riemannianVolumeMeasure I M g) ≤ C := by
  let μ := riemannianVolumeMeasure I M g
  let F := fun x => 256 * cut f 8 x * Real.exp (-f x)
  have hF : Integrable F μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    · exact (continuous_const.mul (cut f 8).contMDiff.continuous).mul
        (Real.continuous_exp.comp f.contMDiff.continuous.neg)
    exact ((cut_support hp hn (by norm_num : (0 : ℝ) < 8)).mul_left).mul_right
  refine ⟨2 * ∫ x, F x ∂μ, ?_⟩
  intro t ht
  have hc := cut_support hp hn ht
  let v := cut f t * (f * f)
  obtain ⟨hi, hz⟩ := compact_flux g f v f hc.mul_right
  let m := fun x => cut f t x * f x ^ 3 * Real.exp (-f x)
  have hm : Integrable m μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    · exact ((cut f t).contMDiff.continuous.mul (f.contMDiff.continuous.pow 3)).mul
        (Real.continuous_exp.comp f.contMDiff.continuous.neg)
    exact hc.mul_right.mul_right
  have est : ∀ x, flux g f v f x + m x / 2 ≤ F x := by
    intro x
    have bound := moment_bound (hn x) (positive g x (gradFun g f x)) (hy x)
      (profile_nonneg (f x / t)) (profile_le _)
      (div_nonpos_of_nonpos_of_nonneg (profile_decreasing (f x / t)) ht.le)
    unfold flux
    dsimp only [v, m, F]
    rw [hl, action_mul, action_mul, cut_action, action_grad]
    simp only [product_at]
    simp only [cut_at]
    rw [mul_div_right_comm, ← add_mul]
    exact mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
  have h := integral_mono (hi.add (hm.div_const 2)) hF est
  simp only [Pi.add_apply] at h
  rw [integral_add hi (hm.div_const 2), hz, integral_div] at h
  change (∫ x, m x ∂μ) ≤ _
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma square (g : SmoothRiemannianMetric I M) (x : M) (v z : TangentSpace I x)
    (c d : ℝ) :
    0 ≤ c ^ 2 * g.inner x v v + 2 * c * d * g.inner x v z + d ^ 2 * g.inner x z z := by
  have h := positive g x (c • v + d • z)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.symm x z v] at h
  linarith

private lemma compare {s u w a d r t k b F L P Y N J j : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) (hu : 1 / 3 ≤ u) (hu' : u ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ s ^ 2) (hy : Y ≤ s)
    (hk : 0 ≤ k) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hcut : a = 0 ∨ (r = 1 ∧ d ^ 2 ≤ k)) (hba : b ≤ a ^ 2)
    (hF : 0 ≤ F) (hFL : F = w * L + P)
    (hJ : J = a * a * (u * w) * L +
      ((d / t * N * a + a * (d / t * N)) * (u * w) + a * a * (j * w + u * P)))
    (hgrad : 0 ≤ (t * a) ^ 2 * j + 2 * (t * a) * (u * d) * N + (u * d) ^ 2 * Y) :
    t ^ 2 * (b * F) ≤ 3 * (t ^ 2 * J + k * (r * s ^ 3)) := by
  rcases hcut with ha | ⟨hr', hd⟩
  · have hb0 : b = 0 := by rw [ha] at hba; nlinarith
    rw [hb0, hJ, ha]
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    positivity
  rw [hr']
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have h1 : (u * d) ^ 2 ≤ k := by
    rw [mul_pow]
    exact le_trans (mul_le_of_le_one_left (sq_nonneg _) hu2) hd
  have h2 : w * ((u * d) ^ 2 * Y) ≤ k * s ^ 3 := by
    calc
      _ ≤ w * ((u * d) ^ 2 * s) := by gcongr
      _ ≤ s ^ 2 * (k * s) := by gcongr
      _ = _ := by ring
  have h3 : t ^ 2 * (b * F) ≤ 3 * t ^ 2 * a ^ 2 * u * F := by
    have h : b ≤ 3 * a ^ 2 * u := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg t) hF)]
  have eq : t ^ 2 * J + w * ((u * d) ^ 2 * Y) =
      t ^ 2 * a ^ 2 * u * F +
      w * ((t * a) ^ 2 * j + 2 * (t * a) * (u * d) * N + (u * d) ^ 2 * Y) := by
    rw [hFL, hJ]
    field_simp
    ring
  linarith only [h2, h3, eq, mul_nonneg hw hgrad]

private lemma cut_order {s b t : ℝ} (hb : 0 < b) (ht : 2 * b ≤ t) :
    profile (s / b) ≤ profile (s / t) ^ 2 := by
  by_cases h : 2 * b ≤ s
  · rw [profile_zero ((le_div_iff₀ hb).mpr h)]
    exact sq_nonneg _
  · have ht' : 0 < t := by linarith
    rw [profile_one ((div_le_one ht').mpr (by linarith)), one_pow]
    exact profile_le _

private lemma cut_range {s t k : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hk : ∀ z ∈ Icc (0 : ℝ) 2, deriv profile z ^ 2 ≤ k) :
    profile (s / t) = 0 ∨
      (profile (s / (2 * t)) = 1 ∧ deriv profile (s / t) ^ 2 ≤ k) := by
  rcases le_total 2 (s / t) with h | h
  · exact Or.inl (profile_zero h)
  · exact Or.inr ⟨profile_one ((div_le_one (by positivity : 0 < 2 * t)).mpr
      ((div_le_iff₀ ht).mp h)), hk _ ⟨div_nonneg hs ht.le, h⟩⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma estimate (g : SmoothRiemannianMetric I M) (f w u : C^∞⟮I, M; ℝ⟯)
    (hn : ∀ x, 0 ≤ f x) (hy : ∀ x, normGradSqFun g f x ≤ f x)
    (hu : ∀ x, 1 / 3 ≤ u x ∧ u x ≤ 1)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ f x ^ 2)
    (hpos : ∀ x, 0 ≤ flux g f w u x)
    {k b t : ℝ} (hk : ∀ z ∈ Icc (0 : ℝ) 2, deriv profile z ^ 2 ≤ k)
    (hb : 0 < b) (hbt : 2 * b ≤ t) (x : M) :
    t ^ 2 * (cut f b x * flux g f w u x) ≤
      3 * (t ^ 2 * flux g f (cut f t * cut f t * (u * w)) u x +
        k * (cut f (2 * t) x * f x ^ 3 * Real.exp (-f x))) := by
  have ht : 0 < t := by linarith
  have hk' : 0 ≤ k := (sq_nonneg _).trans (hk 0 ⟨le_rfl, by norm_num⟩)
  have hF := nonneg_of_mul_nonneg_left (hpos x) (Real.exp_pos (-f x))
  unfold flux
  rw [action_mul _ (cut f t * cut f t), action_mul _ (cut f t), action_mul _ u,
    cut_action, action_grad g u f, action_grad g u u]
  simp only [product_at, cut_at]
  rw [← mul_assoc (profile (f x / b)), ← mul_assoc (t ^ 2) _ (Real.exp _),
    ← mul_assoc (t ^ 2) _ (Real.exp _),
    ← mul_assoc k, ← add_mul, ← mul_assoc 3]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact compare (hn x) ht (hu x).1 (hu x).2 (hw x).1 (hw x).2 (hy x) hk'
    (profile_nonneg _) (profile_nonneg _) (cut_range (hn x) ht hk) (cut_order hb hbt)
    hF rfl rfl (square g x (gradFun g u x) (gradFun g f x) _ _)

private lemma force_zero {D C b : ℝ} (hn : 0 ≤ D)
    (h : ∀ t : ℝ, 2 * b ≤ t → t ^ 2 * D ≤ C) : D = 0 := by
  by_contra hne
  have hd := hn.lt_of_ne (Ne.symm hne)
  obtain ⟨t, ht⟩ := exists_gt (max (2 * b) (max 1 (C / D)))
  obtain ⟨hb, ht'⟩ := max_lt_iff.mp ht
  obtain ⟨ho, hc⟩ := max_lt_iff.mp ht'
  exact (not_lt.mpr (h t hb.le)) (lt_of_lt_of_le ((div_lt_iff₀ hd).mp hc)
    (mul_le_mul_of_nonneg_right (by nlinarith) hn))

/-- Weighted Liouville estimate, phrased so that no global integrability of
the function being integrated by parts, or its derivatives, is needed. -/
-- BEGIN READER weighted_vanishing
theorem weighted_vanishing (g : SmoothRiemannianMetric I M) (f w u : C^∞⟮I, M; ℝ⟯)
    (hp : IsProperMap (f : M → ℝ)) (hn : ∀ x, 0 ≤ f x)
    (hy : ∀ x, normGradSqFun g f x ≤ f x)
    (hl : ∀ x, weightedLaplacian g f f x = 3 / 2 - f x)
    (hu : ∀ x, 1 / 3 ≤ u x ∧ u x ≤ 1)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ f x ^ 2)
    (hpos : ∀ x, 0 ≤ flux g f w u x) :
    ∀ x, flux g f w u x = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨k, hk⟩ := profile_bound
  have hk' : 0 ≤ k := (sq_nonneg _).trans (hk 0 ⟨le_rfl, by norm_num⟩)
  obtain ⟨C, hC⟩ := moment g f hp hn hy hl
  intro p
  let b := f p + 1
  have hb : 0 < b := by dsimp only [b]; linarith [hn p]
  let d : M → ℝ := fun x => cut f b x * flux g f w u x
  have dc : Continuous d := (cut f b).contMDiff.continuous.mul (flux_cont g f w u)
  have di : Integrable d μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g dc
      (cut_support hp hn hb).mul_right
  have dn : 0 ≤ d := fun x => mul_nonneg (profile_nonneg _) (hpos x)
  have dz : ∫ x, d x ∂μ = 0 := by
    apply force_zero (C := 3 * (k * C)) (b := b) (integral_nonneg dn)
    intro t hbt
    have ht : 0 < t := by linarith
    let v := cut f t * cut f t * (u * w)
    obtain ⟨hi, hz⟩ := compact_flux g f v u (cut_support hp hn ht).mul_right.mul_right
    let m := fun x => cut f (2 * t) x * f x ^ 3 * Real.exp (-f x)
    have h2 : 0 < 2 * t := by positivity
    have hm : Integrable m μ := by
      apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      · exact ((cut f (2 * t)).contMDiff.continuous.mul (f.contMDiff.continuous.pow 3)).mul
          (Real.continuous_exp.comp f.contMDiff.continuous.neg)
      exact (cut_support hp hn h2).mul_right.mul_right
    have hi' := hi.const_mul (t ^ 2)
    have hm' := hm.const_mul k
    have h := integral_mono (di.const_mul (t ^ 2)) ((hi'.add hm').const_mul 3)
      (estimate g f w u hn hy hu hw hpos hk hb hbt)
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_const_mul, integral_add hi' hm',
      integral_const_mul, integral_const_mul, hz, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC (2 * t) h2) hk') (by norm_num))
  have he : d =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg dn di).mp dz
  have eq := congrFun ((Continuous.ae_eq_iff_eq μ dc continuous_const).mp he) p
  change profile (f p / b) * flux g f w u p = 0 at eq
  rwa [profile_one ((div_le_one hb).mpr (by dsimp only [b]; linarith)), one_mul] at eq
-- END READER weighted_vanishing

private local instance regular_one : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance regular_two : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance regular_three : IsManifold I 3 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma operator_nonnegative (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (x : M) : metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  rw [mem_algebraicCurvatureOperatorNonnegativeCone]
  intro n c v w
  obtain ⟨a, b, _, he⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.three_bivector_quadratic_realized
      g x hdim (metricAlgebraicCurvatureTensorAt g x) c v w
  rw [← he]
  exact hsec x a b

private lemma three_numbers {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < ricciEigenScalar3 a b c) :
    1 / 3 ≤ ricciEigenNormSq3 a b c * ricciEigenScalar3 a b c ^ (-2 : ℝ) ∧
      ricciEigenNormSq3 a b c * ricciEigenScalar3 a b c ^ (-2 : ℝ) ≤ 1 := by
  rw [Real.rpow_neg hs.le, Real.rpow_two, ← div_eq_mul_inv]
  constructor
  · apply (le_div_iff₀ (pow_pos hs 2)).mpr
    unfold ricciEigenNormSq3 ricciEigenScalar3
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  · exact (div_le_one (pow_pos hs 2)).mpr
      (ricciEigenNormSq3_le_scalar_sq_of_nonnegative _ _ _ ha hb hc)

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- A uniform bound even when the positive scalar curvature tends to zero. -/
-- BEGIN READER ratio_bounds
theorem ratio_bounds (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x) (x : M) :
    1 / 3 ≤ ricciNormSqScalarRatio g hR x ∧ ricciNormSqScalarRatio g hR x ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, a, b, c, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  have hnonneg (i : Fin 3) :
      0 ≤ ricciDiag3 ((b + c) / 2) ((a + c) / 2) ((a + b) / 2) i i := by
    rw [← hdiag.2 i i, ricciCompAt_apply]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative g x
      (operator_nonnegative g hdim hsec x) _
  have ha := hnonneg 0
  have hb := hnonneg 1
  have hc := hnonneg 2
  change 0 ≤ (b + c) / 2 at ha
  change 0 ≤ (a + c) / 2 at hb
  change 0 ≤ (a + b) / 2 at hc
  let S := normSq0S g x 2 (metricRicciAt g x)
  change 1 / 3 ≤ S * metricScalarAt g x ^ (-2 : ℝ) ∧ S * metricScalarAt g x ^ (-2 : ℝ) ≤ 1
  unfold S
  rw [normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he _ _ _ hdiag, hdiag.1]
  exact three_numbers (by linarith) (by linarith) (by linarith) (hdiag.1 ▸ hR x)
-- END READER ratio_bounds

open DifferentialGeometry.Geometry.Curvature.DimensionThree.NormedSpace
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
variable [ConnectedSpace M]

/-- With zero reaction defect the absence of rank one would make every point round. -/
-- BEGIN READER rank_one
theorem rank_one [NoncompactSpace M] (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (hzero : ∀ x : M, ricciReactionDefectAt g x = 0) :
    ∃ x : M, metricCurvatureOperatorRankAt g x hdim = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have cone := operator_nonnegative g hdim hsec
  by_contra! hnone
  have hein : ∀ (x : M) (v w : TangentSpace I x),
      metricRicciAt g x (vec2 (I := I) v w) = metricScalarAt g x / 3 * g.inner x v w := by
    intro x
    apply metricRicciAt_eq_scalar_div_three_of_ricciReactionDefectAt_eq_zero_of_sectional_pos
      g x hdim (hzero x)
    intro v w hvw
    by_contra! hn
    have hpair : vec2 (I := I) v w = ![v, w] := by
      funext i
      fin_cases i <;> simp [vec2]
    rw [hpair] at hvw
    have hg := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
    rw [Riemannian.sectionalCurvatureDenominator_def] at hg
    rcases NormedSpace.metricCurvatureOperatorRankAt_eq_zero_or_one_of_null_sectional
        g x hdim (cone x) (hzero x) hg (le_antisymm hn (hsec x v w)) with hz | ho
    · exact (hR x).ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero g x
        ((metricCurvatureOperatorRankAt_eq_zero_iff g x hdim).mp hz))
    · exact hnone x ho
  obtain ⟨r, hr⟩ := metricScalar_const_of_dScalar_zero g (by
    intro x
    obtain ⟨e, _, _, _, he, _⟩ := exists_orthonormal_curvature_eigenframe g x hdim
    exact dScalar_zero_ein3_at g e delta3 (orthonormal_invBasis3 g e he) hein)
  have hrp : 0 < r := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    rw [← hr x]
    exact hR x
  have hcompact : CompactSpace M := bonnet_myers_compactSpace_of_complete_metric g hc
    (by omega) (show 0 < r / 6 by positivity) (by
      intro x v
      rw [← metricRicciAt_apply_eq_ricciTensor, hein, hr, hdim]
      push_cast
      exact le_of_eq (by ring))
  exact not_compactSpace_iff.mpr inferInstance hcompact
-- END READER rank_one

omit [ConnectedSpace M] [SigmaCompactSpace M] in
/-- The density integrated against ordinary Riemannian volume. The two factors
of scalar curvature in the multiplier absorb the extra drift. -/
-- BEGIN READER ratio_flux
theorem ratio_flux {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : gradientRicciSoliton g f 1) (hR : ∀ x : M, 0 < metricScalarAt g x) (x : M) :
    let R : C^∞⟮I, M; ℝ⟯ := ⟨fun y => metricScalarAt g y, metricScalar_smooth g⟩
    flux g f (R * R) (ricciNormSqScalarRatio g hR) x =
      R x ^ 2 * (2 * R x ^ (-4 : ℝ) * normSq0S g x 3 (ricciGradientCouplingAt g x) +
        4 * R x ^ (-3 : ℝ) * ricciReactionDefectAt g x) * Real.exp (-f x) := by
  let R : C^∞⟮I, M; ℝ⟯ := ⟨fun y => metricScalarAt g y, metricScalar_smooth g⟩
  let u := ricciNormSqScalarRatio g hR
  have hr : 0 < R x := hR x
  have hi : weightedLaplacian g f u x +
      2 * R x ^ (-1 : ℝ) * g.inner x (gradFun g R x) (gradFun g u x) =
      2 * R x ^ (-4 : ℝ) * normSq0S g x 3 (ricciGradientCouplingAt g x) +
        4 * R x ^ (-3 : ℝ) * ricciReactionDefectAt g x :=
    gradientRicciSoliton_ricci_norm_sq_scalar_ratio_identity h hR x
  change flux g f (R * R) u x =
    R x ^ 2 * (2 * R x ^ (-4 : ℝ) * normSq0S g x 3 (ricciGradientCouplingAt g x) +
      4 * R x ^ (-3 : ℝ) * ricciReactionDefectAt g x) * Real.exp (-f x)
  unfold flux
  rw [product_at R R, action_mul (gradG g u) R R, action_grad g u R,
    g.symm x (gradFun g u x) (gradFun g R x),
    ← hi, Real.rpow_neg_one]
  field_simp [hr.ne']
  ring
-- END READER ratio_flux

/-- Both terms vanish on the complete shrinker. No curvature bound at infinity
and no integrability assumptions on the derivatives are required. -/
-- BEGIN READER ratio_rigidity
theorem ratio_rigidity {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x) (x : M) :
    ricciGradientCouplingAt g x = 0 ∧ ricciReactionDefectAt g x = 0 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let R : C^∞⟮I, M; ℝ⟯ := ⟨fun y => metricScalarAt g y, metricScalar_smooth g⟩
  let u := ricciNormSqScalarRatio g hR
  let w := R * R
  have hf (y : M) : R y + normGradSqFun g f y = f y := h.2.2 y
  have hy (y : M) : normGradSqFun g f y ≤ f y := by
    have hr : 0 < R y := hR y
    linarith [hf y]
  have hw (y : M) : 0 ≤ w y ∧ w y ≤ f y ^ 2 := by
    change 0 ≤ R y * R y ∧ R y * R y ≤ f y ^ 2
    have h0 : 0 ≤ normGradSqFun g f y := positive g y (gradFun g f y)
    have hr : 0 < R y := hR y
    rw [← sq]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ hr.le (by linarith [hf y]) 2⟩
  have hl (y : M) : weightedLaplacian g f f y = 3 / 2 - f y := by
    rw [normalizedGradientRicciSoliton_weightedLaplacian_potential h, hdim]
    norm_num
  have eq (y : M) : flux g f w u y =
      R y ^ 2 * (2 * R y ^ (-4 : ℝ) * normSq0S g y 3 (ricciGradientCouplingAt g y) +
        4 * R y ^ (-3 : ℝ) * ricciReactionDefectAt g y) * Real.exp (-f y) :=
    ratio_flux h.2.1 hR y
  have hpos (y : M) : 0 ≤ flux g f w u y := by
    rw [eq]
    have hr : 0 < R y := hR y
    have ht := normSq0S_nonneg g y 3 (ricciGradientCouplingAt g y)
    have hd := ricciReactionDefectAt_nonneg_of_finrank_eq_three g y hdim
    positivity
  have hz := weighted_vanishing g f w u
    (normalizedGradientRicciSoliton_potential_isProperMap h)
    (normalizedGradientRicciSoliton_potential_nonneg h) hy hl
    (ratio_bounds g hdim hsec hR) hw hpos x
  rw [eq] at hz
  have hr : 0 < R x := hR x
  have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (Real.exp_pos _).ne')).resolve_left (pow_pos hr 2).ne'
  have ht := normSq0S_nonneg g x 3 (ricciGradientCouplingAt g x)
  have hd := ricciReactionDefectAt_nonneg_of_finrank_eq_three g x hdim
  have ha : 0 < 2 * R x ^ (-4 : ℝ) := by positivity
  have hb : 0 < 4 * R x ^ (-3 : ℝ) := by positivity
  obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le ht) (mul_nonneg hb.le hd)).mp hs
  exact ⟨(normSq0S_eq_zero_iff g x 3 _).mp ((mul_eq_zero.mp a).resolve_left ha.ne'),
    (mul_eq_zero.mp b).resolve_left hb.ne'⟩
-- END READER ratio_rigidity

/-- Divide the Ricci tensor by its positive trace. -/
def ricciRatio (g : SmoothRiemannianMetric I M) (hR : ∀ x : M, 0 < metricScalarAt g x) :=
  tensor0SFieldSmulByFun ∞ (fun x => (metricScalarAt g x)⁻¹)
    ((metricScalar_smooth g).inv₀ fun x => (hR x).ne') (metricRicci g)

omit [ConnectedSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- Differentiate Ric = R T and cancel dR on arbitrary smooth slots. -/
-- BEGIN READER parallel_of_coupling_zero
theorem parallel_of_coupling_zero (g : SmoothRiemannianMetric I M)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (x : M) (hz : ricciGradientCouplingAt g x = 0) :
    totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0 := by
  let R := fun y => metricScalarAt g y
  let S := metricRicci g
  let T := ricciRatio g hR
  let cov := LeviCivita g
  have ident (y : M) (a : Fin 2 → TangentSpace I y) : S y a = R y * T y a := by
    dsimp only [T, ricciRatio, R, S]
    rw [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hR y).ne', one_mul]
  have tensor : R x • totalNabla0SFun 2 cov S x =
      Tensor0SSpace.product (differential1FormFun (I := I) R x) (S x) :=
    sub_eq_zero.mp hz
  apply tensor0SSpace_ext 3 x
  intro a
  -- Extend the three prescribed vectors to smooth fields.
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (a 0)
  choose V hV using fun i : Fin 2 => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (a i.succ)
  let v := fun y : M => fun i : Fin 2 => V i y
  have hslots : a = Fin.cons (X x) (v x) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hX.symm
    · simpa only [Fin.cons_succ] using (hV j).symm
  have first : a ∘ Fin.castAdd 2 = fun _ : Fin 1 => X x := by
    funext i
    fin_cases i
    exact hX.symm
  have last : a ∘ Fin.natAdd 1 = v x := by
    funext i
    fin_cases i
    · exact (hV 0).symm
    · exact (hV 1).symm
  have he := congrArg (fun B : Tensor0SSpace 3 I x => B a) tensor
  rw [Tensor0SSpace.smul_apply, smul_eq_mul, Tensor0SSpace.product_apply, first, last,
    differential1FormFun_apply_eq_mvfderiv, hslots, totalNabla0SFun_apply_section] at he
  rw [Tensor0SSpace.zero_apply, hslots, totalNabla0SFun_apply_section]
  have hd := (tensor0SField_eval_smooth_slots_contMDiffAt T V x).mdifferentiableAt (by simp)
  rw [nabla0SFun_eval_smooth_slots cov X V S] at he
  rw [nabla0SFun_eval_smooth_slots cov X V T]
  -- Write S = R T in the differentiated value and in each connection term.
  simp only [ident, ← Finset.mul_sum] at he
  rw [Operator.mvfderiv_mul (X x) ((metricScalar_smooth g x).mdifferentiableAt (by simp)) hd]
    at he
  apply (mul_eq_zero.mp (show R x ^ 2 * _ = 0 from ?_)).resolve_left (pow_pos (hR x) 2).ne'
  linarith only [he]
-- END READER parallel_of_coupling_zero

/-- The normalized Ricci tensor itself is parallel on the complete shrinker. -/
-- BEGIN READER parallel_ratio
theorem parallel_ratio {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x) (x : M) :
    totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0 := by
  exact parallel_of_coupling_zero g hR x (ratio_rigidity h hdim hsec hR x).1
-- END READER parallel_ratio

/-- No orientation hypothesis is needed to identify the model cover. -/
-- BEGIN READER cylinder_cover
theorem cylinder_cover [NoncompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential g f cover := by
  obtain ⟨x, hx⟩ := rank_one g h.1 hdim hsec hR (fun y => (ratio_rigidity h hdim hsec hR y).2)
  exact exists_roundThreeCylinder_solitonModelCovering_of_nonnegative_of_rank_one
    h hdim (operator_nonnegative g hdim hsec) hx
-- END READER cylinder_cover

/-- Oriented cylinder rigidity, including the metric and the shifted potential
on both possible quotients. The input potential has arbitrary additive constant. -/
-- BEGIN READER cylinder_rigidity
theorem cylinder_rigidity [NoncompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hc : RiemannianMetricComplete g) (h : gradientRicciSoliton g f 1)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (hΩ : ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) :
    ∃ C : ℝ,
      let F := f + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (n := ∞) C
      normalizedGradientRicciSoliton g F ∧
      ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
        solitonModelCovering roundThreeCylinderShrinkerMetric
          roundThreeCylinderShrinkerPotential g F cover ∧
        ((coveringDeckGroup cover = ⊥ ∧
          ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ≃ₘ⟮
              (𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ M,
            (∀ x, e x = cover x) ∧
            Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
            ∀ x, F (e x) = 1 + x.2 ^ 2 / 4) ∨
        (coveringDeckGroup cover = cylinderDiagonalGroup ∧
          ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
            (∀ x, e (cylinderDiagonalQuotientDiffeomorph
              (cylinderDiagonalQuotientMap x)) = cover x) ∧
            Diffeomorph.pullbackMetricCross g
              (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
            ∀ x, F (e (cylinderDiagonalQuotientDiffeomorph x)) =
              cylinderDiagonalQuotientPotential x)) := by
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant h
  let F := f + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (n := ∞) C
  have hn : normalizedGradientRicciSoliton g F := by
    refine ⟨hc, gradientRicciSoliton_add_const h C, ?_⟩
    intro x
    have he : normGradSqFun g ((f : M → ℝ) + (fun _ : M => C)) x =
        normGradSqFun g f x := by
      simp only [normGradSqFun_def]
      rw [Operator.gradFun_add g ((f.contMDiff x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := C)), Operator.gradFun_const]
      simp
    change metricScalarAt g x + normGradSqFun g ((f : M → ℝ) + (fun _ : M => C)) x = f x + C
    rw [he]
    have hx := hC x
    change metricScalarAt g x + normGradSqFun g f x - 1 * f x = C at hx
    linarith
  obtain ⟨cover, hπ⟩ := cylinder_cover hn hdim hsec hR
  refine ⟨C, hn, cover, hπ, ?_⟩
  exact
   solitonModelCovering_roundThreeCylinder_target_isometry_dichotomy_of_exists_nonvanishing_top_form
      hπ hΩ
-- END READER cylinder_rigidity

end RicciFlow.Geometry.CylinderRigidity
