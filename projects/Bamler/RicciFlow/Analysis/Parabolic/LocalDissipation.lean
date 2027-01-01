/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: The DifferentialGeometry contributors, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteScalarComparison

/-!
# Quantitative dissipation through one local cutoff

Adapted portions are Copyright 2026 The DifferentialGeometry contributors and
remain under Apache-2.0. The project header grants no additional license and
does not alter that existing license. See `licenses/DifferentialGeometry-Apache-2.0.txt`
and `licenses/DifferentialGeometry-NOTICE.txt` at the repository root.

The product and cross-term calculation is adapted from the pinned
CompleteScalarComparison proof in DifferentialGeometry. This finite-cutoff form
retains the initial value and the explicit boundary error, instead of passing
to an exhaustion. Only points where the cutoff is positive require the
curvature or reaction bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradient_product_local (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (x : M)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y)
    (hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y)
    (hgf : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) g f)) x)
    (hgh : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) g h)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g (fun y => f y * h y))) x := by
  have hr := mdifferentiableAt_add_section
    (hf.self_of_nhds.smul_section hgh) (hh.self_of_nhds.smul_section hgf)
  apply hr.congr_of_eventuallyEq
  filter_upwards [hf, hh] with y hfy hhy
  exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I))) (gradientFun_mul g hfy hhy)

/-- The cutoff square absorbs the tensor-gradient dissipation and leaves
an explicit boundary error. -/
theorem cutoff_square_dissipation_bound
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (T ε t : ℝ)
    (χ q : ℝ → M → ℝ) (x : M) (F : ParabolicCutoffLowerSupportAt G T ε χ t x)
    (B a w : ℝ) (hε : 0 ≤ ε) (hχ : χ t x ∈ Icc 0 1)
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hq : 0 ≤ q t x) (hqB : q t x ≤ B)
    (htime : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 T) t)
    (hspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y)
    (hgrad : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) (G.metric t) (q t))) x)
    (hgradSq : (G.metric t).inner x (gradientFun (I := I) (G.metric t) (q t) x)
      (gradientFun (I := I) (G.metric t) (q t) x) ≤ 4 * B * w)
    (hP : parabolicOperatorWithDrift G T (fun _ _ => 0) q t x ≤ -2 * w + a * q t x) :
    parabolicOperatorWithDrift G T (fun _ _ => 0) (fun s y => F.phi s y ^ 2 * q s y) t x ≤
      a * (F.phi t x ^ 2 * q t x) + 18 * ε * B := by
  let φ := F.phi
  let ψ := fun s y => φ s y * φ s y
  have hφ : φ t x ∈ Icc 0 1 := by simpa only [φ, F.eq_at] using hχ
  have hφ0 := hφ.1
  have hψtime := F.time_diff.mul F.time_diff
  have hψspace := F.space_diff_nhds.mono fun y hy => hy.mul hy
  have hψgrad := gradient_product_local (G.metric t) (φ t) (φ t) x
    F.space_diff_nhds F.space_diff_nhds F.grad_diff F.grad_diff
  have hψ := parabolic_mul_local G T (fun _ _ => 0) φ φ t x F.time_diff F.time_diff
    F.space_diff_nhds F.space_diff_nhds F.grad_diff F.grad_diff
  have hψq := parabolic_mul_local G T (fun _ _ => 0) ψ q t x hψtime htime
    hψspace hspace hψgrad hgrad
  have hvec : gradientFun (I := I) (G.metric t) (ψ t) x =
      (2 * φ t x) • gradientFun (I := I) (G.metric t) (φ t) x :=
    gradientFun_mul_self (G.metric t) F.space_diff_nhds.self_of_nhds
  have hnorm : (G.metric t).inner x (gradientFun (I := I) (G.metric t) (ψ t) x)
      (gradientFun (I := I) (G.metric t) (ψ t) x) ≤ (4 * ε * φ t x) * (φ t x ^ 2) := by
    rw [hvec]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left F.grad_sq_le (sq_nonneg (2 * φ t x))
    nlinarith only [hh]
  have hcross := cutoff_gradient_cross_le (G.metric t) x
    (gradientFun (I := I) (G.metric t) (ψ t) x) (gradientFun (I := I) (G.metric t) (q t) x)
    (4 * ε * φ t x) (φ t x ^ 2) B w (by positivity) (sq_nonneg _) hB hw hnorm hgradSq
  have hψP : parabolicOperatorWithDrift G T (fun _ _ => 0) ψ t x ≤ 2 * ε * φ t x := by
    have hg0 := metric_inner_self_nonneg (G.metric t) x (gradientFun (I := I) (G.metric t) (φ t) x)
    have hp := mul_le_mul_of_nonneg_left F.parabolic_le hφ.1
    simp only [gradientAt] at hψ
    dsimp only [ψ]
    nlinarith only [hψ, hp, hg0]
  have hp1 := mul_le_mul_of_nonneg_left hP (sq_nonneg (φ t x))
  have hp2 := mul_le_mul_of_nonneg_left hψP hq
  have hqterm := mul_le_mul_of_nonneg_left hqB (show 0 ≤ 2 * ε * φ t x by positivity)
  have hφterm := mul_le_mul_of_nonneg_left hφ.2 (show 0 ≤ 18 * ε * B by positivity)
  have hwterm := mul_nonneg (sq_nonneg (φ t x)) hw
  simp only [gradientAt] at hψq
  dsimp only [ψ, φ] at hψq hp1 hp2 hcross hqterm hφterm hwterm ⊢
  simp only [pow_two]
  nlinarith only [hψq, hp1, hp2, hcross, hqterm, hφterm, hwterm]

variable [I.Boundaryless]

/-- A finite cutoff gives a quantitative local estimate. In particular, its
error can tend to zero along a sequence independently of the initial bound. -/
theorem local_dissipation_bound_of_cutoff
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) {T ε : ℝ} (hT : 0 < T)
    (cut : ParabolicCutoff G T ε) (q w : ℝ → M → ℝ) {a B A : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hcont : ContinuousOn (fun p : ℝ × M => q p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x, 0 < cut.chi t x →
      DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 T) t)
    (hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t))
    (hinit : ∀ x, cut.chi 0 x ^ 2 * q 0 x ≤ A)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x → q t x ≤ B)
    (hw : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ w t x)
    (hgrad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x, 0 < cut.chi t x → 0 < q t x →
      (G.metric t).inner x (gradientFun (G.metric t) (q t) x)
        (gradientFun (G.metric t) (q t) x) ≤ 4 * B * w t x)
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x, 0 < cut.chi t x → 0 < q t x →
      parabolicOperatorWithDrift G T (fun _ _ => 0) q t x ≤ -2 * w t x + a * q t x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      cut.chi t x ^ 2 * q t x ≤ Real.exp (a * t) * (A + (18 * ε * B) * t) := by
  let Q := fun s x => cut.chi s x ^ 2 * q s x
  apply scalar_linear_reaction_bound_support G T hT (fun _ _ => 0) Q
    cut.support cut.support_compact a (18 * ε * B) A ha
    (mul_nonneg (mul_nonneg (by norm_num) cut.err_nonneg) hB) hA
  · exact (cut.joint_cont.pow 2).mul (hcont.mono (prod_mono subset_rfl (subset_univ _)))
  · intro s hs x hx
    simp only [Q, cut.support_zero s hs x hx, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, le_refl]
  · exact hinit
  · intro s hs hp x hpos
    have hχpos : 0 < cut.chi s x := by
      by_contra hn
      have hz : cut.chi s x = 0 := le_antisymm (le_of_not_gt hn) (cut.range s hs x).1
      simp only [Q, hz, zero_pow (by norm_num : 2 ≠ 0), zero_mul, lt_self_iff_false] at hpos
    have hqpos : 0 < q s x := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hn))) hpos
    obtain ⟨F⟩ := cut.lowerSupport s hs hp x hχpos
    have hsp : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q s) y :=
      Eventually.of_forall fun y => (hspace s hs hp).mdifferentiableAt (by simp)
    have hg := gradientFun_mdiffAt (G.metric s) (hspace s hs hp) x
    have hFsp := F.space_diff_nhds.mono fun y hy => hy.mul hy
    have hFg := gradient_product_local (G.metric s) (F.phi s) (F.phi s) x
      F.space_diff_nhds F.space_diff_nhds F.grad_diff F.grad_diff
    refine ⟨fun r y => (F.phi r y * F.phi r y) * q r y, ?_, ?_,
      (F.time_diff.mul F.time_diff).mul (htime s hs hp x hχpos),
      hFsp.and hsp |>.mono (fun y hy => hy.1.mul hy.2),
      gradient_product_local (G.metric s) (fun y => F.phi s y * F.phi s y) (q s) x
        hFsp hsp hFg hg, ?_⟩
    · simp only [F.eq_at, Q, pow_two]
    · have hpositive : ∀ᶠ p in 𝓝[spacetimeSlab (M := M) T] (s, x), 0 < q p.1 p.2 :=
        Tendsto.eventually_const_lt hqpos (hcont (s, x) ⟨hs, mem_univ x⟩)
      filter_upwards [F.lower_nhds, hpositive] with p hF hq
      dsimp only [Q]
      rw [← pow_two]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF.1 hF.2 2) hq.le
    · simpa only [pow_two] using cutoff_square_dissipation_bound G T ε s cut.chi q x F
        B a (w s x) cut.err_nonneg (cut.range s hs x) hB (hw s hs x) hqpos.le
        (hbound s hs x hχpos) (htime s hs hp x hχpos) hsp hg
        (hgrad s hs hp x hχpos hqpos) (hheat s hs hp x hχpos hqpos)

end DifferentialGeometry.Analysis
