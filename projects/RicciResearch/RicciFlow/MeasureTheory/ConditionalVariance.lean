/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith

/-!
# Hilbert-valued conditional variance

The conditional expectation is Mathlib's actual conditional expectation, not
an arbitrary predictor with assumed orthogonality. Applying this input to the
parallel-transport deficit still requires constructing the geometric path law
and identifying conditional transport in measurable orthonormal frames.
-/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace RicciFlow.MeasureTheory

variable {Ω F : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Orthogonal decomposition for the actual L2 conditional expectation. -/
theorem condExpL2_norm_sq_pythagoras (hm : m ≤ m₀) (f : Ω →₂[μ] F) :
    ‖f‖ ^ 2 = ‖(condExpL2 F ℝ hm f : Ω →₂[μ] F)‖ ^ 2 +
      ‖f - (condExpL2 F ℝ hm f : Ω →₂[μ] F)‖ ^ 2 := by
  let c : Ω →₂[μ] F := condExpL2 F ℝ hm f
  have hc : inner ℝ c c = inner ℝ f c :=
    inner_condExpL2_eq_inner_fun hm f c (aestronglyMeasurable_condExpL2 hm f)
  have he := norm_sub_sq_real f c
  rw [real_inner_self_eq_norm_sq] at hc
  change ‖f‖ ^ 2 = ‖c‖ ^ 2 + ‖f - c‖ ^ 2
  nlinarith

omit [CompleteSpace F] in
private theorem integral_norm_sq_toLp {f : Ω → F} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω, real_inner_self_eq_norm_sq]

/-- Conditional expectation decomposes the second moment on any finite measure. -/
theorem integral_condExp_norm_sq_pythagoras [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {f : Ω → F} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ) +
      ∫ ω, ‖f ω - (μ[f | m]) ω‖ ^ 2 ∂μ := by
  let c : Ω →₂[μ] F := condExpL2 F ℝ hm (hf.toLp f)
  have hc : c =ᵐ[μ] μ[f | m] := hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  have hci : (∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ) = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc] with ω hω
    rw [hω, real_inner_self_eq_norm_sq]
  have hdi : (∫ ω, ‖f ω - (μ[f | m]) ω‖ ^ 2 ∂μ) =
      ‖hf.toLp f - c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hc, Lp.coeFn_sub (hf.toLp f) c] with ω hfω hcω hdω
    simp only [hdω, Pi.sub_apply, hfω, hcω, real_inner_self_eq_norm_sq]
  rw [integral_norm_sq_toLp hf, hci, hdi]
  exact condExpL2_norm_sq_pythagoras hm (hf.toLp f)

/-- Equality of the two second moments means endpoint measurability almost surely. -/
theorem integral_condExp_norm_sq_eq_iff [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {f : Ω → F} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) = (∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ) ↔
      f =ᵐ[μ] μ[f | m] := by
  let c : Ω →₂[μ] F := condExpL2 F ℝ hm (hf.toLp f)
  have hc : c =ᵐ[μ] μ[f | m] := hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  have hmem : MemLp (μ[f | m]) 2 μ := (memLp_congr_ae hc).mp (Lp.memLp c)
  have hdiff := (memLp_two_iff_integrable_sq_norm
    (hf.sub hmem).aestronglyMeasurable).mp (hf.sub hmem)
  have hp := integral_condExp_norm_sq_pythagoras hm hf
  constructor
  · intro he
    have hz : (∫ ω, ‖f ω - (μ[f | m]) ω‖ ^ 2 ∂μ) = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
      (by simpa using hdiff)).mp hz
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  · intro he
    exact integral_congr_ae (he.fun_comp (fun z : F => ‖z‖ ^ 2))

/-- For constant squared length, the conditional variance is the loss in the mean. -/
theorem constant_norm_sq_sub_condExp [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {f : Ω → F} (hf : MemLp f 2 μ) {c : ℝ}
    (hc : ∀ᵐ ω ∂μ, ‖f ω‖ ^ 2 = c) :
    c - (∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ) =
      ∫ ω, ‖f ω - (μ[f | m]) ω‖ ^ 2 ∂μ := by
  have hmoment : (∫ ω, ‖f ω‖ ^ 2 ∂μ) = c := by
    calc
      _ = ∫ _ : Ω, c ∂μ := integral_congr_ae hc
      _ = c := by simp
  have hp := integral_condExp_norm_sq_pythagoras hm hf
  rw [hmoment] at hp
  linarith

end RicciFlow.MeasureTheory
