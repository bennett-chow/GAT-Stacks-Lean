import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Polarization of the completed integral norm law. This supplies the
original complex L2 pairing for evaluated regularity vectors, without a
smooth representative and without assuming their pointwise inner products
are integrable in advance. -/

noncomputable section
open MeasureTheory

namespace IndexTheory.SpinCIndex.ProCompletedInnerProductConsumer

variable {X G H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)]
  [∀ x, InnerProductSpace ℂ (B x)]

/-- The complex inner-product integral is determined by the original
completed squared-norm law. Its integrability is proved by polarization. -/
theorem integral_inner_of_completed_norm
    (μ : Measure X) (J : G →L[ℂ] H) (ev : ∀ x, G →L[ℂ] B x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) μ)
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2) (w v : G) :
    Integrable (fun x => inner ℂ (ev x w) (ev x v)) μ ∧
      (∫ x, inner ℂ (ev x w) (ev x v) ∂μ) = inner ℂ (J w) (J v) := by
  let N (u : G) (x : X) : ℂ := (‖ev x u‖ ^ 2 : ℝ)
  have hN (u : G) : Integrable (N u) μ := (hi u).ofReal
  have hNi (u : G) : (∫ x, N u x ∂μ) = (‖J u‖ ^ 2 : ℝ) := by
    rw [show (fun x => N u x) = (fun x => ((‖ev x u‖ ^ 2 : ℝ) : ℂ)) from rfl,
      integral_complex_ofReal, hn]
  have he : (fun x => inner ℂ (ev x w) (ev x v)) =
      (fun x => (N (w + v) x - N (w - v) x +
        (N (w - (RCLike.I : ℂ) • v) x - N (w + (RCLike.I : ℂ) • v) x) * RCLike.I) / 4) := by
    funext x
    rw [inner_eq_sum_norm_sq_div_four]
    simp only [N, map_add, map_sub, map_smul, Complex.ofReal_pow]
    rfl
  rw [he]
  have h₁ : Integrable (fun x => N (w + v) x - N (w - v) x) μ :=
    (hN (w + v)).sub (hN (w - v))
  have h₂ : Integrable (fun x => N (w - (RCLike.I : ℂ) • v) x -
      N (w + (RCLike.I : ℂ) • v) x) μ :=
    (hN (w - (RCLike.I : ℂ) • v)).sub (hN (w + (RCLike.I : ℂ) • v))
  refine ⟨(h₁.add (h₂.mul_const RCLike.I)).div_const 4, ?_⟩
  rw [integral_div, integral_add h₁ (h₂.mul_const RCLike.I),
    integral_sub (hN (w + v)) (hN (w - v)), integral_mul_const,
    integral_sub (hN (w - (RCLike.I : ℂ) • v)) (hN (w + (RCLike.I : ℂ) • v)),
    hNi, hNi, hNi, hNi]
  rw [inner_eq_sum_norm_sq_div_four]
  simp only [map_add, map_sub, map_smul, Complex.ofReal_pow]
  rfl

#check @integral_inner_of_completed_norm
#print axioms integral_inner_of_completed_norm

end IndexTheory.SpinCIndex.ProCompletedInnerProductConsumer
