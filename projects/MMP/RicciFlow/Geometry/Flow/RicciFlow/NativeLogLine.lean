/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePlaneDensity

/-! # Hessian on a line for a pair of log quadratics -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Read the genuine Hessian from a scalar restriction along
one affine direction, with positive values at the base point. -/
def nativeLogLineContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (z v : E) (s L A B C : ℝ), ContDiffAt ℝ 2 F z → 0 < A →
    (∀ r : ℝ, F (z + r • v) = (1 - s) * Real.log (1 + r ^ 2 * L) +
      s * Real.log (A + 2 * r * B + r ^ 2 * C)) →
    fderiv ℝ (fderiv ℝ F) z v v =
      (1 - s) * (2 * L) + s * (2 * C / A - 4 * B ^ 2 / A ^ 2)

private theorem log_jet (A B C : ℝ) (ha : 0 < A) :
    ∃ g : ℝ → ℝ, HasDerivAt g (2 * C / A - 4 * B ^ 2 / A ^ 2) 0 ∧
      ∀ᶠ r in 𝓝 0, HasDerivAt (fun x : ℝ => Real.log (A + 2 * x * B + x ^ 2 * C)) (g r) r := by
  let f := fun x : ℝ => A + 2 * x * B + x ^ 2 * C
  let d := fun x : ℝ => 2 * B + 2 * x * C
  have hf (x : ℝ) : HasDerivAt f (d x) x := by
    simpa [f, d] using! ((((hasDerivAt_id' x).const_mul 2).mul_const B).const_add A).add
      (((hasDerivAt_id' x).pow 2).mul_const C)
  have hd : HasDerivAt d (2 * C) 0 := by
    simpa [d] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const C).const_add (2 * B)
  have h0 : f 0 ≠ 0 := by simpa [f] using ha.ne'
  refine ⟨fun x => d x / f x, ?_, ?_⟩
  · convert hd.div (hf 0) h0 using 1
    simp [d, f]
    field_simp
    ring
  filter_upwards [(hf 0).continuousAt.eventually_ne h0] with r hr
  exact (hf r).log hr

/-- The second derivative of the affine restriction evaluates
the real Hessian, with no acceleration term. -/
theorem native_log_line : nativeLogLineContract := by
  intro E _ _ F z v s L A B C hF ha he
  let u := fun r : ℝ => z + r • v
  have h0 : u 0 = z := by simp [u]
  have hu (r : ℝ) : HasDerivAt u v r := by
    simpa [u] using ((hasDerivAt_id' r).smul_const v).const_add z
  have hj : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  have hh := (hj.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hu 0) h0.symm
  have hd := hh.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [Function.comp_apply, h0, map_zero, add_zero] at hd
  obtain ⟨g, hg, hg'⟩ := log_jet 1 0 L zero_lt_one
  obtain ⟨k, hk, hk'⟩ := log_jet A B C ha
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), div_one,
    zero_div, sub_zero] at hg hg'
  apply hd.unique
  apply ((hg.const_mul (1 - s)).add (hk.const_mul s)).congr_of_eventuallyEq
  have ht : Tendsto u (𝓝 0) (𝓝 z) := h0 ▸ (hu 0).continuousAt.tendsto
  filter_upwards [hg', hk', ht.eventually (hF.eventually (by norm_num))] with r hr hs hf
  have hh' := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hu r)
  have hq := (hr.const_mul (1 - s)).add (hs.const_mul s)
  exact hh'.unique (hq.congr_of_eventuallyEq (Eventually.of_forall he))

end DifferentialGeometry.PDE.RicciFlow
end
