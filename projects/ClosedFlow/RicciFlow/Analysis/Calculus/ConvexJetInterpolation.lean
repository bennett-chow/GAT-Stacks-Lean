/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Uniform convergence plus derivative bounds on a convex body give `C^k` convergence

On a bounded convex set `B` containing a ball `ball c r`, a sequence of maps smooth at every
point of `B` that converges to `0` uniformly on `B` and has every derivative uniformly bounded
on `B` converges to `0` in every `C^k` on `B` (an interpolation inequality; no subsequence).

* `norm_fderiv_apply_le_of_convex`: second-order Taylor bound along a segment in `B`,
  `‖Dφ(x) w‖ ≤ 2 sup_B ‖φ‖ + sup_B ‖D²φ‖ · ‖w‖²` when `x, x + w ∈ B`;
* `norm_fderiv_le_of_convex_ball`: hence, for `0 < l ≤ 1`, with `D` a diameter bound,
  `‖Dφ(x)‖ ≤ (2 / r) (4 sup ‖φ‖ / l + 2 sup ‖D²φ‖ l D²)` on `B`;
* `eventually_norm_iteratedFDeriv_le_of_convex`: the sequence statement, by induction on `k`.

The point of the convex-body form is that `B` may be closed with boundary (a closed time
window), where no open neighbourhood with the bounds is available.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **Second-order Taylor bound in a convex set.** If `x` and `x + w` lie in the convex set
`B`, `‖φ‖ ≤ s` and `‖D²φ‖ ≤ M` on `B`, then `‖Dφ(x) w‖ ≤ 2 s + M ‖w‖²`. -/
theorem norm_fderiv_apply_le_of_convex {B : Set F} (hB : Convex ℝ B) {φ : F → G}
    (hφ : ∀ y ∈ B, DifferentiableAt ℝ φ y)
    (hφ' : ∀ y ∈ B, DifferentiableAt ℝ (fderiv ℝ φ) y) {s M : ℝ}
    (hs : ∀ y ∈ B, ‖φ y‖ ≤ s) (hM : ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M)
    {x w : F} (hx : x ∈ B) (hxw : x + w ∈ B) :
    ‖fderiv ℝ φ x w‖ ≤ 2 * s + M * ‖w‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hSB : segment ℝ x (x + w) ⊆ B := hB.segment_subset hx hxw
  have hyS : ∀ y ∈ segment ℝ x (x + w), ‖y - x‖ ≤ ‖w‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hlip : ∀ y ∈ B, ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ M * ‖y - x‖ := fun y hy =>
    hB.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hφ' z hz).hasFDerivAt.hasFDerivWithinAt) hM hx hy
  have hψ : ∀ y ∈ segment ℝ x (x + w),
      HasFDerivWithinAt (fun z => φ z - fderiv ℝ φ x (z - x))
        (fderiv ℝ φ y - fderiv ℝ φ x) (segment ℝ x (x + w)) y := by
    intro y hy
    have h1 := (hφ y (hSB hy)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => fderiv ℝ φ x (z - x)) (fderiv ℝ φ x) y := by
      have h := (fderiv ℝ φ x).hasFDerivAt (x := y)
      simpa only [map_sub] using h.sub_const (fderiv ℝ φ x x)
    exact (h1.sub h2).hasFDerivWithinAt
  have hbd : ∀ y ∈ segment ℝ x (x + w), ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ M * ‖w‖ :=
    fun y hy => (hlip y (hSB hy)).trans (mul_le_mul_of_nonneg_left (hyS y hy) hM0)
  have hmv := (convex_segment x (x + w)).norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hbd
    (left_mem_segment ℝ x (x + w)) (right_mem_segment ℝ x (x + w))
  simp only [sub_self, map_zero, sub_zero, add_sub_cancel_left] at hmv
  have e : fderiv ℝ φ x w =
      (φ (x + w) - φ x) - (φ (x + w) - fderiv ℝ φ x w - φ x) := by abel
  calc ‖fderiv ℝ φ x w‖
      ≤ ‖φ (x + w) - φ x‖ + ‖φ (x + w) - fderiv ℝ φ x w - φ x‖ := by
        have h := norm_sub_le (φ (x + w) - φ x) (φ (x + w) - fderiv ℝ φ x w - φ x)
        rwa [← e] at h
    _ ≤ (‖φ (x + w)‖ + ‖φ x‖) + M * ‖w‖ * ‖w‖ := add_le_add (norm_sub_le _ _) hmv
    _ ≤ (s + s) + M * ‖w‖ * ‖w‖ := add_le_add_left (add_le_add (hs _ hxw) (hs _ hx)) _
    _ = 2 * s + M * ‖w‖ ^ 2 := by ring

/-- **Interpolation of the first derivative on a convex body.** If the convex set `B` contains
`ball c r`, has diameter at most `D`, `‖φ‖ ≤ s` and `‖D²φ‖ ≤ M` on `B`, then for every
`l ∈ (0, 1]` and `x ∈ B`, `‖Dφ(x)‖ ≤ (2 / r) (4 s / l + 2 M l D²)`. -/
theorem norm_fderiv_le_of_convex_ball {B : Set F} (hB : Convex ℝ B) {φ : F → G}
    (hφ : ∀ y ∈ B, DifferentiableAt ℝ φ y)
    (hφ' : ∀ y ∈ B, DifferentiableAt ℝ (fderiv ℝ φ) y) {s M : ℝ}
    (hs : ∀ y ∈ B, ‖φ y‖ ≤ s) (hM : ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M)
    {c : F} {r : ℝ} (hr : 0 < r) (hball : ball c r ⊆ B) {D : ℝ}
    (hD : ∀ y ∈ B, ∀ z ∈ B, ‖z - y‖ ≤ D) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    {x : F} (hx : x ∈ B) :
    ‖fderiv ℝ φ x‖ ≤ 2 / r * (4 * s / l + 2 * M * l * D ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs x hx)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x hx x hx)
  have key : ∀ z ∈ B, ‖fderiv ℝ φ x (z - x)‖ ≤ 2 * s / l + M * l * D ^ 2 := by
    intro z hz
    have hmem : x + l • (z - x) ∈ B := hB.add_smul_sub_mem hx hz ⟨hl0.le, hl1⟩
    have h := norm_fderiv_apply_le_of_convex hB hφ hφ' hs hM hx hmem
    rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hl0] at h
    have hzD : ‖z - x‖ ≤ D := hD x hx z hz
    have h2 : l * ‖fderiv ℝ φ x (z - x)‖ ≤ l * (2 * s / l + M * l * D ^ 2) := by
      calc l * ‖fderiv ℝ φ x (z - x)‖ ≤ 2 * s + M * (l * ‖z - x‖) ^ 2 := h
        _ ≤ 2 * s + M * (l * D) ^ 2 := by gcongr
        _ = l * (2 * s / l + M * l * D ^ 2) := by field_simp
    exact le_of_mul_le_mul_left h2 hl0
  have hcB : c ∈ B := hball (mem_ball_self hr)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
  have hv : c + (r / 2) • u ∈ B := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have e : fderiv ℝ φ x ((r / 2) • u) =
      fderiv ℝ φ x (c + (r / 2) • u - x) - fderiv ℝ φ x (c - x) := by
    rw [← map_sub]; congr 1; abel
  have hnv : ‖fderiv ℝ φ x ((r / 2) • u)‖ = r / 2 * ‖fderiv ℝ φ x u‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := key _ hv
  have h2 := key _ hcB
  have h3 : r / 2 * ‖fderiv ℝ φ x u‖ ≤ 2 * (2 * s / l + M * l * D ^ 2) := by
    rw [← hnv, e]
    calc _ ≤ ‖fderiv ℝ φ x (c + (r / 2) • u - x)‖ + ‖fderiv ℝ φ x (c - x)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  have h4 : ‖fderiv ℝ φ x u‖ * r ≤ 2 * (4 * s / l + 2 * M * l * D ^ 2) := by
    have e3 : 2 * (4 * s / l + 2 * M * l * D ^ 2) = 4 * (2 * s / l + M * l * D ^ 2) := by
      ring
    rw [e3]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  exact h4

/-- **Uniform convergence and bounds give `C^k` convergence on a convex body.** Let `B` be a
bounded convex set containing a ball, and `f i` eventually smooth at every point of `B`, with
every derivative eventually bounded on `B` and `f i → 0` uniformly on `B`. Then every
derivative of `f i` tends to `0` uniformly on `B`. -/
theorem eventually_norm_iteratedFDeriv_le_of_convex {B : Set F} (hB : Convex ℝ B)
    (hBb : Bornology.IsBounded B) {c : F} {r : ℝ} (hr : 0 < r) (hball : ball c r ⊆ B)
    {f : ℕ → F → G} (hsm : ∀ᶠ i in atTop, ∀ y ∈ B, ContDiffAt ℝ ∞ (f i) y)
    (hb : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in atTop, ∀ y ∈ B, ‖iteratedFDeriv ℝ k (f i) y‖ ≤ M)
    (h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ B, ‖f i y‖ ≤ ε) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ B, ‖iteratedFDeriv ℝ k (f i) y‖ ≤ ε := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ y ∈ B, ∀ z ∈ B, ‖z - y‖ ≤ D := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hBb
    exact ⟨D, fun y hy z hz => by rw [← dist_eq_norm]; exact hD hz hy⟩
  intro k
  induction k with
  | zero =>
    intro ε hε
    filter_upwards [h0 ε hε] with i hi y hy
    rw [norm_iteratedFDeriv_zero]
    exact hi y hy
  | succ k ih =>
    intro ε hε
    obtain ⟨M, hM⟩ := hb (k + 2)
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    set l := min 1 (ε * r / (8 * (M' * D ^ 2 + 1))) with hl
    have hl0 : 0 < l := lt_min one_pos (by positivity)
    have hl1 : l ≤ 1 := min_le_left _ _
    filter_upwards [hsm, hM, ih (ε * l * r / 16) (by positivity)] with i hsi hMi hki x hx
    have hφ : ∀ y ∈ B, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f i)) y := fun y hy =>
      (hsi y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)
    have hφ' : ∀ y ∈ B, DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ k (f i))) y := by
      intro y hy
      rw [fderiv_iteratedFDeriv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => F) G).differentiableAt
        |>.comp y ((hsi y hy).differentiableAt_iteratedFDeriv
          (by exact_mod_cast ENat.natCast_lt_top _))
    have hM2 : ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k (f i))) y‖ ≤ M' := by
      intro y hy
      rw [fderiv_iteratedFDeriv, LinearIsometryEquiv.comp_fderiv]
      refine le_trans ?_ ((le_of_eq norm_fderiv_iteratedFDeriv).trans
        ((hMi y hy).trans (le_max_left _ _)))
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
      rw [ContinuousLinearMap.comp_apply]
      refine le_of_eq_of_le ?_ (ContinuousLinearMap.le_opNorm _ u)
      exact LinearIsometryEquiv.norm_map _ _
    have hmain := norm_fderiv_le_of_convex_ball hB hφ hφ' hki hM2 hr hball hD hl0 hl1 hx
    rw [← norm_fderiv_iteratedFDeriv]
    refine hmain.trans ?_
    have hlle : l * (8 * (M' * D ^ 2 + 1)) ≤ ε * r := by
      have := min_le_right 1 (ε * r / (8 * (M' * D ^ 2 + 1)))
      rw [← hl, le_div_iff₀ (by positivity)] at this
      exact this
    have e1 : 2 / r * (4 * (ε * l * r / 16) / l + 2 * M' * l * D ^ 2) =
        ε / 2 + 4 * (M' * D ^ 2 * l) / r := by
      field_simp; ring
    rw [e1]
    have h4 : 4 * (M' * D ^ 2 * l) / r ≤ ε / 2 := by
      rw [div_le_iff₀ hr]
      nlinarith [mul_nonneg hM'0 (sq_nonneg D)]
    linarith

end RicciFlow.Analysis.Calculus
