/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionOffDiagonal
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseEquation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Localized L2 Gaussian decay for actual exhaustion evolution

Testing the proved Davies-Gaffney pairing against the actual indicator
restriction of the evolved L2 class gives the square integral over an arbitrary
measurable target set. The exact smooth heat representative has the same
integral. No finite-volume assumption on either separated set is required.
-/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionHeat_local_sq_offDiagonal
    (S T : Set M) (hT : MeasurableSet T) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal r ≤ riemannianEDistOf g x y)
    (F : L2) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → x ∈ S) :
    (∫ x in T, regularExhaustionHeatFunction I g t F x ^ 2
      ∂riemannianVolumeMeasure I M g) ≤ Real.exp (-(r ^ 2) / (2 * t)) * ‖F‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let U := regularExhaustionHeatSemigroup I g t F
  have hmem : MemLp (T.indicator (U : M → ℝ)) 2 μ := (Lp.memLp U).indicator hT
  let G : L2 := hmem.toLp (T.indicator (U : M → ℝ))
  have hG : (G : M → ℝ) =ᵐ[μ] T.indicator (U : M → ℝ) := hmem.coeFn_toLp
  have hGs : ∀ᵐ x ∂μ, G x ≠ 0 → x ∈ T := by
    filter_upwards [hG] with x hx
    rw [hx]
    exact fun h => by by_contra hnot; exact h (indicator_of_notMem hnot _)
  have heq : inner ℝ U G = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq G, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    change inner ℝ (U x) (G x) = inner ℝ (G x) (G x)
    rw [hx]
    by_cases hxT : x ∈ T
    · rw [indicator_of_mem hxT]
    · rw [indicator_of_notMem hxT]; simp
  have hgaff := regularExhaustionHeat_davies_gaffney I g S T hr ht hsep F G hF hGs
  rw [← regularExhaustionHeatSemigroup_apply_pos I g ht] at hgaff
  change |inner ℝ U G| ≤ _ at hgaff
  rw [heq, abs_of_nonneg (sq_nonneg _)] at hgaff
  have hnorm : ‖G‖ ≤ Real.exp (-(r ^ 2) / (4 * t)) * ‖F‖ := by
    rcases (norm_nonneg G).eq_or_lt with hG0 | hG0
    · rw [← hG0]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · apply (mul_le_mul_iff_right₀ hG0).mp
      simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hgaff
  have hnormsq : (∫ x in T, regularExhaustionHeatFunction I g t F x ^ 2 ∂μ) = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq G, L2.inner_def, ← integral_indicator hT]
    apply integral_congr_ae
    have hae : (fun x => regularExhaustionHeatFunction I g t F x) =ᵐ[μ] U := by
      rw [regularExhaustionHeatFunction_pos I g t ht]
      exact regularExhaustionSmoothHeat_ae I g t ht F
    filter_upwards [hG, hae] with x hx hu
    change T.indicator (fun x => regularExhaustionHeatFunction I g t F x ^ 2) x =
      inner ℝ (G x) (G x)
    rw [hx]
    by_cases hxT : x ∈ T
    · rw [indicator_of_mem hxT, indicator_of_mem hxT, hu]
      simp only [RCLike.inner_apply, conj_trivial, pow_two]
    · rw [indicator_of_notMem hxT, indicator_of_notMem hxT]; simp
  rw [hnormsq]
  apply ((sq_le_sq₀ (norm_nonneg G)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr hnorm).trans_eq
  rw [mul_pow]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
