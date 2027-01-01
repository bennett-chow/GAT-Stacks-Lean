/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPenalty

/-! # Time comparison at the last clock of a moving-disc test -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Time regularity on the fixed disc and the flow equation at t.
The real Gram determinant uses one fixed central frame. The
additive term is harmonic on the disc at that clock alone. -/
def nativeDiscEvolution (F D : ℝ → ℂ → ℝ) (t : ℝ) (L : ℂ → ℝ) : Prop :=
  (∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧
    ContinuousOn (Function.uncurry F) (I ×ˢ closedBall 0 1) ∧
    ContinuousOn (Function.uncurry D) (I ×ˢ closedBall 0 1) ∧
    ∀ r ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt (fun s => F s z) (D r z) r) ∧
  ∃ (h : ℂ → ℝ) (R : ℝ), 1 < R ∧ ContDiffOn ℝ 2 h (ball 0 R) ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, D t z = L z + h z ∧
      fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I = 0

/-- The maximum need only hold from the left. -/
def nativeDiscClockContract : Prop :=
  ∀ (m f l u : ℝ → ℝ) (t dm df dl du c ε : ℝ),
    HasDerivAt m dm t → HasDerivAt f df t → HasDerivAt l dl t → HasDerivAt u du t →
    IsLocalMaxOn (fun s => m s - f s - Real.exp (l s) * c - ε * u s) (Iic t) t →
    Real.exp (l t) * c * dl + ε * du ≤ dm - df

private theorem max_from_left (f : ℝ → ℝ) (t d : ℝ) (h : HasDerivAt f d t)
    (hm : IsLocalMaxOn f (Iic t) t) : 0 ≤ d := by
  have ht : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp h.hasDerivWithinAt
  have he : ∀ᶠ s in 𝓝[<] t, f s ≤ f t :=
    (show ∀ᶠ s in 𝓝[≤] t, f s ≤ f t from hm).filter_mono
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  apply ge_of_tendsto ht
  filter_upwards [he, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hs) (sub_nonpos.mpr (le_of_lt hst))

/-- The derivative is taken at an interior clock of the flow,
possibly on the final time face of the maximization set. -/
theorem native_disc_clock : nativeDiscClockContract := by
  intro m f l u t dm df dl du c ε hm hf hl hu h
  have hd := max_from_left _ t _ (((hm.sub hf).sub (hl.exp.mul_const c)).sub
    (hu.const_mul ε)) h
  linarith only [hd]

end DifferentialGeometry.PDE.RicciFlow
end
