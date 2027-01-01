/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.ProfileSupport

/-! # Uniform cutoff errors from exponentially scaled distance supports -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Uniform heat-operator error for the compact distance profile. -/
def distanceCutoffError (n K T a : ℝ) : ℝ :=
  DifferentialGeometry.Analysis.CutoffProfile.derivBound *
    ((2 * n + 1) * a ^ 2 * Real.exp (2 * K * T) +
      n * Real.sqrt K * a * Real.exp (K * T))

/-- The error is nonnegative for a nonnegative dimension coefficient and scale. -/
theorem distanceCutoffError_nonneg {n K T a : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) :
    0 ≤ distanceCutoffError n K T a := by
  unfold distanceCutoffError
  exact mul_nonneg DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg (by positivity)

/-- The cutoff error is monotone in the upper time for nonnegative curvature. -/
theorem distanceCutoffError_mono_time {n K S T a : ℝ}
    (hn : 0 ≤ n) (hK : 0 ≤ K) (ha : 0 ≤ a) (hST : S ≤ T) :
    distanceCutoffError n K S a ≤ distanceCutoffError n K T a := by
  unfold distanceCutoffError
  apply mul_le_mul_of_nonneg_left _
    DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2 * n + 1) * a ^ 2)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hST (by positivity))
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ n * Real.sqrt K * a)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hST hK)

/-- Pointwise upper distance supports produce lower cutoff supports with errors
uniform in the center and in the selected closed time slab. -/
theorem exponential_cutoff_lower_support
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T t n K C a : ℝ} (htT : t ≤ T)
    (hn : 0 ≤ n) (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : 0 < a)
    (hprofile : ∀ z : ℝ, (deriv DifferentialGeometry.Analysis.CutoffProfile.value z) ^ 2 ≤
      C * DifferentialGeometry.Analysis.CutoffProfile.value z)
    (d : ℝ → M → ℝ) (x : M)
    (hd : ContinuousWithinAt (fun p : ℝ × M => d p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set M)) (t, x))
    (hsupport : 0 < d t x → ∃ ψ : ℝ → M → ℝ,
      ψ t x = Real.exp (K * t) * d t x ∧
      (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (univ : Set M)] (t, x),
        Real.exp (K * p.1) * d p.1 p.2 ≤ ψ p.1 p.2) ∧
      DifferentiableWithinAt ℝ (fun s => ψ s x) (Icc 0 T) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ t) y) ∧
      MDiffAt (T% fun y => gradientFun (G.metric t) (ψ t) y) x ∧
      (G.metric t).inner x (gradientFun (G.metric t) (ψ t) x)
        (gradientFun (G.metric t) (ψ t) x) = Real.exp (2 * K * t) ∧
      -Real.exp (K * t) * (2 * n / d t x + n * Real.sqrt K) ≤
        parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) ψ t x) :
    let χ := fun s y => DifferentialGeometry.Analysis.CutoffProfile.value
      (a * (Real.exp (K * s) * d s y))
    ∃ φ : ℝ → M → ℝ,
      φ t x = χ t x ∧
      (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
      DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 T) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y => gradientFun (G.metric t) (φ t) y) x ∧
      parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) φ t x ≤
        distanceCutoffError n K T a ∧
      (G.metric t).inner x (gradientFun (G.metric t) (φ t) x)
        (gradientFun (G.metric t) (φ t) x) ≤
          (C * a ^ 2 * Real.exp (2 * K * T)) * φ t x := by
  dsimp only
  have hε : 0 ≤ C * a ^ 2 * Real.exp (2 * K * T) := by positivity
  by_cases hinner : a * (Real.exp (K * t) * d t x) < 1
  · have hecont : Continuous (fun p : ℝ × M => Real.exp (K * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have hc : ContinuousWithinAt (fun p : ℝ × M => a * (Real.exp (K * p.1) * d p.1 p.2))
        (Icc 0 T ×ˢ (univ : Set M)) (t, x) :=
      continuousWithinAt_const.mul
        (hecont.continuousAt.continuousWithinAt.mul hd)
    have hnear := hc.eventually (Iio_mem_nhds hinner)
    refine ⟨fun _ _ => 1,
      (DifferentialGeometry.Analysis.CutoffProfile.one_of_le_one hinner.le).symm,
      ?_, (differentiableAt_const (1 : ℝ)).differentiableWithinAt,
      Eventually.of_forall (fun _ => mdifferentiableAt_const), ?_, ?_, ?_⟩
    · filter_upwards [hnear] with p hp
      exact (DifferentialGeometry.Analysis.CutoffProfile.one_of_le_one hp.le).ge
    · simpa only [gradientFun_const] using!
        (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffAt.mdifferentiableAt
          one_ne_zero
    · rw [parabolic_const]
      exact distanceCutoffError_nonneg hn ha.le
    · simpa only [gradientFun_const, map_zero, mul_one] using hε
  have houter : 1 ≤ a * (Real.exp (K * t) * d t x) := le_of_not_gt hinner
  have hr : 0 < d t x := by
    have hp : 0 < a * Real.exp (K * t) * d t x := by nlinarith only [houter]
    exact (mul_pos_iff.mp hp).resolve_right (fun hh =>
      (not_lt_of_ge (mul_nonneg ha.le (Real.exp_pos _).le)) hh.1) |>.2
  obtain ⟨ψ, heq, hupper, htime, hspace, hgrad, hnorm, hop⟩ := hsupport hr
  let B := Real.exp (K * t) * (2 * n / d t x + n * Real.sqrt K)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hJ : 0 ≤ Real.exp (2 * K * t) := (Real.exp_pos _).le
  obtain ⟨he, hlower, hd, hs, hg, hp, hsq⟩ :=
    profile_lower_support G ha.le hB hJ hprofile x ψ
      (fun s y => Real.exp (K * s) * d s y) heq hupper htime hspace hgrad hnorm.le
      (by simpa only [B, neg_mul] using hop)
  refine ⟨fun s y => DifferentialGeometry.Analysis.CutoffProfile.value (a * ψ s y),
    he, hlower.mono (fun _ hh => hh.2), hd, hs, hg, hp.trans ?_, hsq.trans ?_⟩
  · have hdiv : 1 / d t x ≤ a * Real.exp (K * t) := by
      apply (div_le_iff₀ hr).mpr
      nlinarith only [houter]
    have hBbound : B ≤ Real.exp (K * t) *
        (2 * n * (a * Real.exp (K * t)) + n * Real.sqrt K) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add _ le_rfl
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * n)
    have he1 : Real.exp (K * t) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hK)
    have he2 : Real.exp (2 * K * t) ≤ Real.exp (2 * K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (by positivity))
    have hexp : Real.exp (K * t) * Real.exp (K * t) = Real.exp (2 * K * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hfirst := mul_le_mul_of_nonneg_left hBbound ha.le
    have hsecond := mul_le_mul_of_nonneg_left he2
      (show 0 ≤ (2 * n + 1) * a ^ 2 by positivity)
    have hthird := mul_le_mul_of_nonneg_left he1
      (show 0 ≤ n * Real.sqrt K * a by positivity)
    unfold distanceCutoffError
    apply mul_le_mul_of_nonneg_left _
      DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
    have halg : a * B + a ^ 2 * Real.exp (2 * K * t) ≤
        (2 * n + 1) * a ^ 2 * Real.exp (2 * K * t) +
          n * Real.sqrt K * a * Real.exp (K * t) := by
      calc
        _ ≤ a * (Real.exp (K * t) *
            (2 * n * (a * Real.exp (K * t)) + n * Real.sqrt K)) +
              a ^ 2 * Real.exp (2 * K * t) := add_le_add hfirst le_rfl
        _ = _ := by rw [← hexp]; ring
    linarith only [halg, hsecond, hthird]
  · apply mul_le_mul_of_nonneg_right _
      (DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C * a ^ 2)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (by positivity))

end RicciFlow.Analysis.Parabolic
