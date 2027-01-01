/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PDE
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual Euclidean heat equation and shifted Gaussians

ER-MODEL-zero-initial-entropy: scalar PDE data only. No assertion about
canonical Ricci-flow kernel entropies or heat-kernel existence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Real InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The actual Euclidean Laplacian is the trace of the explicit second kernel derivative. -/
theorem heatKernel_laplacian (t : ℝ) (x : V) :
    (laplacian (heatKernel (V := V) t) : V → ℝ) x = ∑ i : Fin (Module.finrank ℝ V),
      heatD2 t ((stdOrthonormalBasis ℝ V) i) ((stdOrthonormalBasis ℝ V) i) x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have h : fderiv ℝ (heatKernel (V := V) t) = heatD1Map t :=
    funext fun x => (heatKernel_hasFDeriv x).fderiv
  rw [h, (heatD1Map_hasFDeriv t x).fderiv]
  simp

/-- The existing explicit Euclidean kernel satisfies the actual heat equation. -/
theorem heatKernel_solves_heat [Nontrivial V] {t : ℝ} (ht : 0 < t) (x : V) :
    deriv (fun s => heatKernel s x) t = (laplacian (heatKernel (V := V) t) : V → ℝ) x := by
  rw [heatKernel_laplacian]
  exact (heatKernel_heatEq ht x).deriv

/-- Translation commutes with the actual Euclidean Laplacian. -/
theorem laplacian_comp_sub (f : V → ℝ) (c x : V) :
    (laplacian (fun y => f (y - c)) : V → ℝ) x = (laplacian f : V → ℝ) (x - c) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]

omit [FiniteDimensional ℝ V] in
/-- Joint smoothness of the explicit Euclidean kernel for positive time. -/
theorem heatKernel_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => heatKernel p.1 p.2) {p | 0 < p.1} := by
  intro p hp
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × V => Real.sqrt p.1) p :=
    contDiffAt_fst.sqrt hp.ne'
  have hi := hs.inv (Real.sqrt_pos.mpr hp).ne'
  have hn := (hi.smul contDiffAt_snd).norm_sq ℝ
  exact (((hs.pow (Module.finrank ℝ V)).inv
    (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')).mul
      (contDiffAt_const.mul ((contDiffAt_const.mul hn).exp))).contDiffWithinAt

/-- A translated heat Gaussian with supremum at most one on nonnegative times. -/
def shiftedGaussian (c : V) (t : ℝ) (x : V) : ℝ :=
  baseHeatMass V * heatKernel (1 + t) (x - c)

omit [FiniteDimensional ℝ V] in
/-- The translated Gaussian is jointly smooth on the open slab t > -1. -/
theorem shiftedGaussian_contDiffOn (c : V) :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => shiftedGaussian c p.1 p.2) {p | -1 < p.1} := by
  apply contDiffOn_const.mul
  apply heatKernel_contDiffOn.comp
    ((contDiff_const.add contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  intro p hp
  change 0 < 1 + p.1
  change -1 < p.1 at hp
  linarith

omit [FiniteDimensional ℝ V] in
/-- Each admissible translated Gaussian slice is smooth. -/
theorem shiftedGaussian_spatial_contDiff (c : V) {t : ℝ} (ht : -1 < t) :
    ContDiff ℝ ∞ (shiftedGaussian c t) := by
  rw [← contDiffOn_univ]
  exact ((shiftedGaussian_contDiffOn c).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht))

omit [FiniteDimensional ℝ V] in
/-- Exact unnormalized Gaussian formula with spatial center c. -/
theorem shiftedGaussian_formula (c : V) {t : ℝ} (ht : -1 < t) (x : V) :
    shiftedGaussian c t x = ((Real.sqrt (1 + t)) ^ Module.finrank ℝ V)⁻¹ *
      Real.exp (-‖x - c‖ ^ 2 / (4 * (1 + t))) := by
  have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have he : -(4 : ℝ)⁻¹ * ‖(Real.sqrt (1 + t))⁻¹ • (x - c)‖^2 =
      -‖x - c‖^2 / (4 * (1 + t)) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by linarith)]
    field_simp
  unfold shiftedGaussian heatKernel baseHeat heatScale
  rw [he]
  field_simp [(baseHeatMass_pos (V := V)).ne']

omit [FiniteDimensional ℝ V] in
/-- The translated Gaussian is strictly positive for t > -1. -/
theorem shiftedGaussian_pos (c : V) {t : ℝ} (ht : -1 < t) (x : V) :
    0 < shiftedGaussian c t x := by
  rw [shiftedGaussian_formula c ht]
  exact mul_pos (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (by linarith)) _)) (Real.exp_pos _)

omit [FiniteDimensional ℝ V] in
/-- The translated Gaussian is bounded above by one at nonnegative times. -/
theorem shiftedGaussian_le_one (c : V) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    shiftedGaussian c t x ≤ 1 := by
  rw [shiftedGaussian_formula c (by linarith)]
  have hs : 1 ≤ Real.sqrt (1 + t) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have hp : 1 ≤ Real.sqrt (1 + t) ^ Module.finrank ℝ V := one_le_pow₀ hs
  have hi : (Real.sqrt (1 + t) ^ Module.finrank ℝ V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have he : Real.exp (-‖x - c‖^2 / (4 * (1 + t))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by simpa using hi)

/-- The translated Gaussian satisfies the actual heat equation. -/
theorem shiftedGaussian_hasDerivAt [Nontrivial V] (c : V) {t : ℝ} (ht : -1 < t) (x : V) :
    HasDerivAt (fun s => shiftedGaussian c s x)
      ((laplacian (shiftedGaussian c t) : V → ℝ) x) t := by
  have htime := ((heatKernel_time (by linarith : 0 < 1 + t) (x - c)).comp t
    ((hasDerivAt_id t).const_add 1)).const_mul (baseHeatMass V)
  have hs : ContDiff ℝ ∞ (fun y : V => heatKernel (1 + t) (y - c)) := by
    rw [← contDiffOn_univ]
    exact (heatKernel_contDiffOn.comp
      (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contDiffOn
      (fun _ _ => by change 0 < 1 + t; linarith))
  have hlap : (laplacian (shiftedGaussian c t) : V → ℝ) x =
      baseHeatMass V * heatDt (1 + t) (x - c) := by
    change (laplacian (baseHeatMass V • (fun y : V => heatKernel (1 + t) (y - c))) : V → ℝ) x = _
    rw [laplacian_smul _ (hs.of_le (by norm_num)).contDiffAt, laplacian_comp_sub,
      heatKernel_laplacian, ← heatDt_eq_trace (by linarith)]
    rfl
  rw [hlap]
  simpa only [shiftedGaussian, Function.comp_def, mul_one] using! htime

end DifferentialGeometry.Analysis.Parabolic.Euclidean
