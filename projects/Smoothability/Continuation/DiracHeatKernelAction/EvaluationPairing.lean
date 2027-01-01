import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The original squared-norm integral law determines all complex fiber pairings. -/
noncomputable section
open MeasureTheory
namespace IndexTheory.Index.EvaluationPairing

variable {X G H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup G] [Module ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]

/-- Polarization transfers the original integral norm identity to the actual
complex pairing. No inner-product structure on the regularity space is required. -/
theorem integral_inner_of_integral_norm_sq
    (μ : Measure X) (J : G →L[ℂ] H) (ev : ∀ x, G →L[ℂ] V x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) μ)
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2) (u v : G) :
    Integrable (fun x => inner ℂ (ev x u) (ev x v)) μ ∧
      (∫ x, inner ℂ (ev x u) (ev x v) ∂μ) = inner ℂ (J u) (J v) := by
  let q (w : G) (x : X) : ℂ := (‖ev x w‖ ^ 2 : ℝ)
  have hq (w : G) : Integrable (q w) μ := (hi w).ofReal
  have hqi (w : G) : (∫ x, q w x ∂μ) = (‖J w‖ ^ 2 : ℝ) := by
    rw [show q w = (fun x => ((‖ev x w‖ ^ 2 : ℝ) : ℂ)) from rfl,
      integral_complex_ofReal, hn w]
  have hp (x : X) : inner ℂ (ev x u) (ev x v) =
      (q (u + v) x - q (u - v) x +
        (q (u - (RCLike.I : ℂ) • v) x - q (u + (RCLike.I : ℂ) • v) x) * (RCLike.I : ℂ)) / 4 := by
    convert (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (ev x u) (ev x v)) using 1
    simp only [q, map_add, map_sub, map_smul, Complex.ofReal_pow]
    rfl
  have hpall := funext hp
  have hint : Integrable (fun x => (q (u + v) x - q (u - v) x +
      (q (u - (RCLike.I : ℂ) • v) x - q (u + (RCLike.I : ℂ) • v) x) * (RCLike.I : ℂ)) / 4) μ :=
    ((hq (u + v)).sub (hq (u - v))).add
      (((hq (u - (RCLike.I : ℂ) • v)).sub (hq (u + (RCLike.I : ℂ) • v))).mul_const (RCLike.I : ℂ))
      |>.div_const 4
  refine ⟨hpall.symm ▸ hint, ?_⟩
  rw [hpall, integral_div]
  erw [integral_add ((hq (u + v)).sub (hq (u - v)))
    (((hq (u - (RCLike.I : ℂ) • v)).sub (hq (u + (RCLike.I : ℂ) • v))).mul_const (RCLike.I : ℂ)),
    integral_sub (hq (u + v)) (hq (u - v)), integral_mul_const,
    integral_sub (hq (u - (RCLike.I : ℂ) • v)) (hq (u + (RCLike.I : ℂ) • v)),
    hqi, hqi, hqi, hqi]
  convert (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J u) (J v)).symm using 1
  simp only [map_add, map_sub, map_smul, Complex.ofReal_pow]
  rfl

end IndexTheory.Index.EvaluationPairing
