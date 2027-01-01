/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Pointwise gradient bounds give Lipschitz bounds for the Riemannian length distance

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Theorem 3.36: "Property (6) [of Definition 3.1] is a consequence of [7, Theorem 4.1]". The
cited theorem bounds the *pointwise gradient* `|∇ Φ⁻¹(u_t)|_{g_t}` of a heat evolution, while
Definition 3.1(6) asks for a *Lipschitz bound* for the length metric `d_{g_t}`. This file proves
the bridge between the two forms: if a `C¹` function `f` satisfies
`|df_x(v)| ≤ L · |v|_g` for all tangent vectors, then `|f x - f y| ≤ L · d_g(x, y)`, where `d_g`
is the length distance `riemannianEDistOf g` (the infimum of lengths of `C¹` paths).

The proof integrates the chain rule along the almost-minimizing `C¹` paths supplied by Mathlib's
`exists_lt_locally_constant_of_riemannianEDist_lt`, using the fundamental theorem of calculus
`enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc`. No completeness, compactness or boundaryless
hypothesis is needed; connectedness is used only to exclude infinite distances in the
zero-gradient case.
-/

open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise gradient bound `|df_x(v)| ≤ L · |v|_g` for every tangent vector `v`. -/
def GradientBound (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x),
    |mvfderiv I f x v| ≤ L * Real.sqrt (g.inner x v v)

/-- A constant function satisfies every nonnegative gradient bound. -/
theorem gradientBound_const (g : SmoothRiemannianMetric I M) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    GradientBound g (fun _ => c) L := by
  intro x v
  rw [mvfderiv_const]
  simpa using mul_nonneg hL (Real.sqrt_nonneg _)

/-- Along a `C¹` path, the change of a `C¹` function with gradient bound `L` is at most `L`
times the Riemannian length of the path. -/
theorem edist_le_mul_pathELength (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {L : ℝ≥0} (hgrad : GradientBound g f L) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    edist (f (γ 0)) (f (γ 1)) ≤ L * pathELength I γ 0 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  set h : ℝ → ℝ := f ∘ γ with hh
  have hC : ContDiff ℝ 1 h := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have hFTC := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hC.contDiffOn
    (zero_le_one' ℝ)
  rw [edist_comm, edist_eq_enorm_sub]
  refine hFTC.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun τ => ?_
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ τ) :=
    (hf (γ τ)).mdifferentiableAt one_ne_zero
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ := (hγ τ).mdifferentiableAt one_ne_zero
  set v : TangentSpace I (γ τ) := mfderiv 𝓘(ℝ, ℝ) I γ τ 1 with hv
  have hderiv : deriv h τ = mvfderiv I f (γ τ) v := by
    have hcomp := mvfderiv_comp_apply τ hfd hγd 1
    rw [mvfderiv_eq_fderiv] at hcomp
    rw [← fderiv_apply_one_eq_deriv, hh]
    exact hcomp
  have hspeed : ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner (γ τ) v v)) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner (F := TangentSpace I (γ τ))]
    rfl
  rw [Real.enorm_eq_ofReal_abs, hderiv, hspeed, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul L.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hgrad _ _)

/-- **Gradient bounds are Lipschitz bounds for the length distance.** On a connected manifold,
a `C¹` function whose differential is bounded by `L` in the metric `g` is `L`-Lipschitz for the
Riemannian length distance of `g`. -/
theorem edist_le_mul_riemannianEDistOf [PreconnectedSpace M] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {L : ℝ≥0} (hgrad : GradientBound g f L)
    (x y : M) : edist (f x) (f y) ≤ L * riemannianEDistOf (I := I) g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  set d := riemannianEDistOf (I := I) g x y with hd
  have hdtop : d ≠ ⊤ := riemannianEDistOf_ne_top (I := I) g x y
  -- every number above the distance is the length of a `C¹` path
  have hpath : ∀ r, d < r → edist (f x) (f y) ≤ L * r := by
    intro r hr
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt (I := I) (x := x) (y := y)
        (a := 0) (b := 1) hr zero_lt_one
    have := edist_le_mul_pathELength g hf hgrad hγ
    rw [hγ0, hγ1] at this
    exact this.trans (mul_le_mul_right hlen.le _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rcases eq_or_ne L 0 with rfl | hL
  · have := hpath (d + 1) (ENNReal.lt_add_right hdtop one_ne_zero)
    simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at this
    simp [this]
  · have hεL : (0 : ℝ≥0∞) < ((ε / L : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast div_pos hε (pos_iff_ne_zero.mpr hL)
    have := hpath (d + ((ε / L : ℝ≥0) : ℝ≥0∞)) (ENNReal.lt_add_right hdtop hεL.ne')
    rwa [mul_add, ← ENNReal.coe_mul, mul_div_cancel₀ _ hL] at this

/-- The real form of `edist_le_mul_riemannianEDistOf`. -/
theorem abs_sub_le_mul_riemannianEDistOf [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {L : ℝ≥0}
    (hgrad : GradientBound g f L) (x y : M) :
    |f x - f y| ≤ L * (riemannianEDistOf (I := I) g x y).toReal := by
  have h := edist_le_mul_riemannianEDistOf g hf hgrad x y
  have hfin : (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (riemannianEDistOf_ne_top (I := I) g x y)
  have := ENNReal.toReal_mono hfin h
  rwa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.coe_toReal] at this

end RicciFlow.Analysis.Heat.SmoothKernel

end
