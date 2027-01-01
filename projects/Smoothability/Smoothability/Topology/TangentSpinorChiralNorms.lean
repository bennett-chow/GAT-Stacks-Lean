/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralEnergy

/-! # Contractions of the original native L2 and full H1 chiral projections -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)
local instance chiralNormBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas

/-- Actual native positive projection with the ORIGINAL L2 norm tag. -/
@[expose] def smoothSpinorL2Positive : s.SmoothSpinorL2 →ₗ[ℂ] s.SmoothSpinorL2 :=
  s.nativeSpinorPositive

/-- Actual native negative projection with the ORIGINAL L2 norm tag. -/
@[expose] def smoothSpinorL2Negative : s.SmoothSpinorL2 →ₗ[ℂ] s.SmoothSpinorL2 :=
  s.nativeSpinorNegative

/-- The same native positive map, with the ORIGINAL full H1 energy tag. -/
@[expose] def smoothSpinorH1Positive : s.SmoothSpinorH1 →ₗ[ℂ] s.SmoothSpinorH1 :=
  s.nativeSpinorPositive

/-- The same native negative map, with the ORIGINAL full H1 energy tag. -/
@[expose] def smoothSpinorH1Negative : s.SmoothSpinorH1 →ₗ[ℂ] s.SmoothSpinorH1 :=
  s.nativeSpinorNegative

/-- Original L2 energies split exactly between the actual chiral projections. -/
theorem norm_smoothSpinorL2_chiral_sq (ψ : s.SmoothSpinorL2) :
    ‖ψ‖ ^ 2 = ‖s.smoothSpinorL2Positive ψ‖ ^ 2 + ‖s.smoothSpinorL2Negative ψ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (s.spinorL2Inner ψ ψ).re =
    (s.spinorL2Inner (s.smoothSpinorL2Positive ψ) (s.smoothSpinorL2Positive ψ)).re +
      (s.spinorL2Inner (s.smoothSpinorL2Negative ψ) (s.smoothSpinorL2Negative ψ)).re
  exact congrArg Complex.re (s.spinorL2Inner_chiralProjections ψ ψ)

/-- Original FULL H1 energies split, including their genuine gradient terms. -/
theorem norm_smoothSpinorH1_chiral_sq (ψ : s.SmoothSpinorH1) :
    ‖ψ‖ ^ 2 = ‖s.smoothSpinorH1Positive ψ‖ ^ 2 + ‖s.smoothSpinorH1Negative ψ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (s.spinorH1Inner ψ ψ).re =
    (s.spinorH1Inner (s.smoothSpinorH1Positive ψ) (s.smoothSpinorH1Positive ψ)).re +
      (s.spinorH1Inner (s.smoothSpinorH1Negative ψ) (s.smoothSpinorH1Negative ψ)).re
  exact congrArg Complex.re (s.spinorH1Inner_chiralProjections ψ ψ)

/-- Both original L2 projections are contractive, with no supplied norm bound. -/
theorem norm_smoothSpinorL2_chiral_le (ψ : s.SmoothSpinorL2) :
    ‖s.smoothSpinorL2Positive ψ‖ ≤ ‖ψ‖ ∧ ‖s.smoothSpinorL2Negative ψ‖ ≤ ‖ψ‖ := by
  have h := s.norm_smoothSpinorL2_chiral_sq ψ
  constructor <;> nlinarith [norm_nonneg ψ, norm_nonneg (s.smoothSpinorL2Positive ψ),
    norm_nonneg (s.smoothSpinorL2Negative ψ), sq_nonneg ‖s.smoothSpinorL2Positive ψ‖,
    sq_nonneg ‖s.smoothSpinorL2Negative ψ‖]

/-- Both projections are contractive for the ORIGINAL full H1 norm. -/
theorem norm_smoothSpinorH1_chiral_le (ψ : s.SmoothSpinorH1) :
    ‖s.smoothSpinorH1Positive ψ‖ ≤ ‖ψ‖ ∧ ‖s.smoothSpinorH1Negative ψ‖ ≤ ‖ψ‖ := by
  have h := s.norm_smoothSpinorH1_chiral_sq ψ
  constructor <;> nlinarith [norm_nonneg ψ, norm_nonneg (s.smoothSpinorH1Positive ψ),
    norm_nonneg (s.smoothSpinorH1Negative ψ), sq_nonneg ‖s.smoothSpinorH1Positive ψ‖,
    sq_nonneg ‖s.smoothSpinorH1Negative ψ‖]

/-- Bounded positive native L2 map for the exact original norm. -/
@[expose] def smoothSpinorL2PositiveBounded : s.SmoothSpinorL2 →L[ℂ] s.SmoothSpinorL2 :=
  s.smoothSpinorL2Positive.mkContinuous 1 (fun ψ => by
    simpa only [one_mul] using (s.norm_smoothSpinorL2_chiral_le ψ).1)

/-- Bounded negative native L2 map for the exact original norm. -/
@[expose] def smoothSpinorL2NegativeBounded : s.SmoothSpinorL2 →L[ℂ] s.SmoothSpinorL2 :=
  s.smoothSpinorL2Negative.mkContinuous 1 (fun ψ => by
    simpa only [one_mul] using (s.norm_smoothSpinorL2_chiral_le ψ).2)

/-- Bounded positive native H1 map, derived from the full gradient energy. -/
@[expose] def smoothSpinorH1PositiveBounded : s.SmoothSpinorH1 →L[ℂ] s.SmoothSpinorH1 :=
  s.smoothSpinorH1Positive.mkContinuous 1 (fun ψ => by
    simpa only [one_mul] using (s.norm_smoothSpinorH1_chiral_le ψ).1)

/-- Bounded negative native H1 map, derived from the full gradient energy. -/
@[expose] def smoothSpinorH1NegativeBounded : s.SmoothSpinorH1 →L[ℂ] s.SmoothSpinorH1 :=
  s.smoothSpinorH1Negative.mkContinuous 1 (fun ψ => by
    simpa only [one_mul] using (s.norm_smoothSpinorH1_chiral_le ψ).2)

end Smoothability.TangentSpinLift
