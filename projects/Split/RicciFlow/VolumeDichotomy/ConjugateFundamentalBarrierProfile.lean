/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRamp

/-! # Smooth convex positive parts with exact zero support -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- A positive-part approximation from below, with an exact zero left tail.
These conditions make proper caloric barriers into compact subsolutions. -/
structure ConjugateBarrierPositivePart (δ : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  convex : ConvexOn ℝ univ φ
  left_zero : ∀ s ≤ (0 : ℝ), φ s = 0
  nonneg : ∀ s, 0 ≤ φ s
  le_pos : ∀ s, φ s ≤ max s 0
  ge_sub : ∀ s, s-δ ≤ φ s

/-- Every prescribed positive value error admits an actual smooth convex
profile with the exact support property. -/
theorem exists_conjugateBarrierPositivePart {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ConjugateBarrierPositivePart δ φ := by
  have he := exists_biased_signed_ramp (c₂ := 1) (c₃ := 1) zero_lt_one zero_lt_one
  obtain ⟨n,hnRamp,hnLarge⟩ := (he.and
    (eventually_gt_atTop (max 1 (1/(4*δ))))).exists
  have hn : 0 < n := zero_lt_one.trans ((le_max_left _ _).trans_lt hnLarge)
  let r := 1/(4*n)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r ≤ δ := by
    have hh := (le_max_right (1 : ℝ) (1/(4*δ))).trans_lt hnLarge
    have hmul := (div_lt_iff₀ (by positivity : 0 < 4*δ)).mp hh
    apply (div_le_iff₀ (by positivity : 0 < 4*n)).mpr
    nlinarith only [hmul]
  obtain ⟨J,hJ,hconv,hleft,hright,_⟩ := hnRamp
  let φ := fun s => J (s-r)
  have hsmooth : ContDiff ℝ ∞ φ := hJ.comp (contDiff_id.sub contDiff_const)
  have hφconv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    have hh := hconv.2 (mem_univ (x-r)) (mem_univ (y-r)) ha hb hab
    change J (a*x+b*y-r) ≤ a*J (x-r)+b*J (y-r)
    have heq : a*x+b*y-r = a*(x-r)+b*(y-r) := by
      nlinarith only [congrArg (fun z : ℝ => z*r) hab]
    rw [heq]
    simpa only [smul_eq_mul] using hh
  have hzero (s : ℝ) (hs : s ≤ 0) : φ s = 0 := hleft _ (by dsimp [r]; linarith)
  have hbounds (s : ℝ) := signed_ramp_bounds hr hconv
    (hJ.differentiable (by simp)) hleft hright s
  refine ⟨φ,hsmooth,hφconv,hzero,?_,?_,?_⟩
  · intro s
    exact (le_max_right _ _).trans (hbounds (s-r)).2.2.2.2.1
  · intro s
    by_cases hs : s ≤ 0
    · rw [hzero s hs,max_eq_right hs]
    · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
      have horder : -r ≤ s-r := by linarith
      have hmvt := (convex_Icc (-r) (s-r)).image_sub_le_mul_sub_of_deriv_le
        hJ.continuous.continuousOn ((hJ.differentiable (by simp)).differentiableOn)
        (fun t _ => (hbounds t).2.1)
        (-r) ⟨le_rfl,horder⟩ (s-r) ⟨horder,le_rfl⟩ horder
      rw [hleft (-r) le_rfl] at hmvt
      change J (s-r) ≤ max s 0
      rw [max_eq_left hs0]
      linarith only [hmvt]
  · intro s
    have hh := (le_max_left (s-r) (0 : ℝ)).trans (hbounds (s-r)).2.2.2.2.1
    change s-δ ≤ J (s-r)
    linarith only [hh,hrδ]

/-- Convexity gives the sign of the genuine second scalar derivative. -/
theorem ConjugateBarrierPositivePart.second_nonneg {δ : ℝ} {φ : ℝ → ℝ}
    (H : ConjugateBarrierPositivePart δ φ) (s : ℝ) : 0 ≤ deriv (deriv φ) s := by
  have hm := H.convex.monotoneOn_deriv (fun x _ => H.smooth.differentiable (by simp) x)
  exact (monotoneOn_univ.mp hm).deriv_nonneg

end RicciFlow.VolumeDichotomy
