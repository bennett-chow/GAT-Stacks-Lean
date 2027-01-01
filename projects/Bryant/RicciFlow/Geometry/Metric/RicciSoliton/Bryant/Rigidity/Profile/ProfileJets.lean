/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ModelProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # All finite derivative orders on the scalar-model orbit

Adjoining `(1-B)⁻¹` to `(B,B′)` makes the scalar equation a polynomial autonomous
system. Differentiation along its vector field proves bounds at every fixed derivative
order, also for multipliers whose logarithmic slope is smooth in these three variables.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

private theorem multiplier_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {G : E → E} (hG : ContDiff ℝ ∞ G)
    (hy : ∀ s > 0, HasDerivAt y (G (y s)) s)
    {K : ℝ → ℝ} {L C : E → ℝ} (hL : ContDiff ℝ ∞ L) (hC : ContDiff ℝ ∞ C)
    (hK : ∀ s > 0, HasDerivAt K (L (y s) * K s) s) (n : ℕ) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ ∀ s > 0,
      iteratedDeriv n (fun t => C (y t) * K t) s = H (y s) * K s := by
  induction n with
  | zero => exact ⟨C, hC, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨H, hH, he⟩ := ih
    let J := fun x => fderiv ℝ H x (G x) + H x * L x
    refine ⟨J, ((hH.fderiv_right (m := ∞) le_rfl).clm_apply hG).add (hH.mul hL), ?_⟩
    intro s hs
    have hloc : iteratedDeriv n (fun t => C (y t) * K t) =ᶠ[𝓝 s] fun t => H (y t) * K t := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using he t ht
    have hd := (((hH.differentiable (by simp) (y s)).hasFDerivAt.comp_hasDerivAt s (hy s hs)).mul
      (hK s hs)).congr_of_eventuallyEq hloc
    rw [iteratedDeriv_succ, hd.deriv]
    dsimp [J]
    ring

/-- A smooth observable on a convergent autonomous orbit has bounded derivatives of every
fixed order on the positive tail. -/
theorem bounded_jet_on_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {G : E → E} (hG : ContDiff ℝ ∞ G)
    (hy : ∀ s > 0, HasDerivAt y (G (y s)) s) {p : E} (hl : Tendsto y atTop (𝓝 p))
    {C : E → ℝ} (hC : ContDiff ℝ ∞ C) (n : ℕ) :
    ∃ c > 0, ∀ᶠ s in atTop, |iteratedDeriv n (C ∘ y) s| ≤ c := by
  obtain ⟨H, hH, he⟩ := multiplier_jet (K := fun _ => 1) (L := fun _ => 0) hG hy
    contDiff_const hC (fun s _ => by simpa using hasDerivAt_const s (1 : ℝ)) n
  have hc : |H p| < |H p| + 1 := by linarith
  have hh := (hH.continuous.continuousAt.tendsto.comp hl).abs.eventually (gt_mem_nhds hc)
  refine ⟨_, (abs_nonneg _).trans_lt hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hh] with s hs hbound
  have he' : iteratedDeriv n (C ∘ y) s = H (y s) := by simpa [Function.comp_def] using he s hs
  rw [he']
  exact hbound.le

/-- The polynomial scalar state with coordinates curvature, slope and inverse lapse. -/
def scalarState (B : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ := (B s, deriv B s, (1 - B s)⁻¹)

/-- Polynomial velocity of the four-dimensional normalized scalar state. -/
def scalarField (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2.1, -(v.2.1 + (2 / 3) * (v.1 ^ 2 + v.1 * v.2.1 + v.2.1 ^ 2)) * v.2.2,
    v.2.1 * v.2.2 ^ 2)

namespace ReferenceScalar
variable {B : ℝ → ℝ} (h : ReferenceScalar B)
include h

/-- The model state converges to a definite finite point on the autonomous orbit. -/
theorem state_limit : Tendsto (scalarState B) atTop (𝓝 (0, 0, 1)) := by
  have hb := tendsto_zero_of_mul_argument h.leading
  have hi := ((tendsto_const_nhds (x := (1 : ℝ))).sub hb).inv₀ (by norm_num)
  exact hb.prodMk_nhds (h.slope_zero.prodMk_nhds (by simpa [Pi.sub_def] using hi))

/-- Along the reference the ordinary derivative is the autonomous scalar field. -/
theorem state_derivative {s : ℝ} (hs : 0 < s) :
    HasDerivAt (scalarState B) (scalarField (scalarState B s)) s := by
  have hn : 1 - B s ≠ 0 := (sub_pos.mpr (h.range_pos hs).2).ne'
  have he := h.equation _ hs
  dsimp [scalarResidual] at he
  have hd := (h.hasDeriv hs).prodMk
    ((h.hasDeriv_slope hs).prodMk (((h.hasDeriv hs).const_sub 1).inv hn))
  apply hd.congr_deriv
  change (_, _, _) = (_, _, _)
  congr 1
  congr 1
  · dsimp [scalarField, scalarState]
    rw [← div_eq_mul_inv, eq_div_iff hn]
    linarith
  · dsimp [scalarField, scalarState]
    field_simp

/-- Derivatives of a smooth scalar observable times any weight satisfying a linear first-order
equation remain bounded by a constant times the weight on the tail. -/
theorem jet_le_weight {K : ℝ → ℝ} (L C : ℝ × ℝ × ℝ → ℝ)
    (hL : ContDiff ℝ ∞ L) (hC : ContDiff ℝ ∞ C)
    (hK : ∀ s > 0, HasDerivAt K (L (scalarState B s) * K s) s) (n : ℕ) :
    ∃ c > 0, ∀ᶠ s in atTop,
      |iteratedDeriv n (fun t => C (scalarState B t) * K t) s| ≤ c * |K s| := by
  obtain ⟨H, hH, he⟩ := multiplier_jet (G := scalarField) (by unfold scalarField; fun_prop)
    (fun _ hs => h.state_derivative hs) hL hC hK n
  let c := |H (0, 0, 1)| + 1
  have hc : |H (0, 0, 1)| < c := by dsimp [c]; linarith
  have hh := (hH.continuous.continuousAt.tendsto.comp h.state_limit).abs.eventually (gt_mem_nhds hc)
  refine ⟨c, (abs_nonneg _).trans_lt hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hh] with s hs hb
  rw [he s hs, abs_mul]
  exact mul_le_mul_of_nonneg_right hb.le (abs_nonneg _)

/-- Every fixed scalar derivative order is bounded on the positive tail. -/
theorem bounded_derivatives (n : ℕ) : ∃ c > 0, ∀ᶠ s in atTop, |iteratedDeriv n B s| ≤ c := by
  have hh := h.jet_le_weight (K := fun _ => 1) (fun _ => 0) Prod.fst contDiff_const contDiff_fst
    (fun s _ => by simpa using hasDerivAt_const s (1 : ℝ)) n
  simpa [scalarState] using hh

/-- A linear scalar ODE with coefficient depending smoothly on the state controls all
derivatives of its solution by that solution's absolute value. -/
theorem derivatives_le_of_log_slope {K : ℝ → ℝ} (L : ℝ × ℝ × ℝ → ℝ)
    (hL : ContDiff ℝ ∞ L) (hK : ∀ s > 0, HasDerivAt K (L (scalarState B s) * K s) s) (n : ℕ) :
    ∃ c > 0, ∀ᶠ s in atTop, |iteratedDeriv n K s| ≤ c * |K s| := by
  simpa using h.jet_le_weight L (fun _ => 1) hL contDiff_const hK n

end ReferenceScalar
end BryantBlueprint
