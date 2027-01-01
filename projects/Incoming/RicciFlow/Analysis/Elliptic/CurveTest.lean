/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanRegistration
import RicciFlow.Analysis.Elliptic.CurveSubmean

/-! # Sufficient geometric data for a corrected holomorphic disk test -/

open MeasureTheory Set Function
open scoped ContDiff Topology

namespace Real.LeviMean

variable {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A disk lifted to the joint chart with a smooth spatial primitive B.
The prescribed extra correction e is added to that primitive before
taking the mean excess. The image lies in W, which can be a single parameter slice. -/
def IsCurveTest (d : LeviMean Y) (A : E →L[ℝ] E) (b : E → E → ℝ)
    (U : Set E) (R : ℝ) (Φ : E × ℝ × ℝ → Y) (e : E × ℝ × ℝ → ℝ)
    (W : Set (E × ℝ × ℝ)) : Prop :=
  ∃ (γ : ℂ → E × ℝ × ℝ) (B : E × ℝ × ℝ → ℝ) (ν : Measure Circle),
    IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧ ContDiff ℝ ∞ B ∧
    Continuous (uncurry b) ∧ ContDiff ℝ ∞ γ ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ∀ᶠ w in 𝓝 z,
      fderiv ℝ γ w Complex.I = jointComplex A (fderiv ℝ γ w 1)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → γ z ∈ U ×ˢ (Ioo (-R) R ×ˢ univ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → γ z ∈ W) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → let y := γ z
      ∀ w s t, leviTest A B w s t y.1 y.2.1 y.2.2 = b y.1 w / 2) ∧
    d.IsBoundaryTest ν (Φ ∘ γ) (fun z => B (γ z) + e (γ z))

variable [BorelSpace Y] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ}
  {A : E →L[ℝ] E} {b : E → E → ℝ} {u : E → ℝ → ℝ}
  {W : Set (E × ℝ × ℝ)} {d : LeviMean Y} {Φ : E × ℝ × ℝ → Y} {f : Y → ℝ} {e : E × ℝ × ℝ → ℝ}

/-- The extra correction has two equivalent descriptions. It occurs
in the background of the tested input and in the potential of the
positive joint current. -/
theorem IsCurveTest.passes (test : d.IsCurveTest A b U R Φ e W)
    (sq : ∀ v, A (A v) = -v) (ho : IsOpen U) (hΦ : Continuous Φ) (he : Continuous e)
    (hf : Continuous f) (h : HasPositiveJointCurrent μ U R A b u)
    (same : ∀ y ∈ W, y ∈ U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ)) →
      f (Φ y) + e y = u y.1 y.2.1) :
    d.Tests 0 f := by
  obtain ⟨γ, B, ν, hp, hi, hb, joint, smooth, cr, inside, inSlice, primitive, boundary⟩ := test
  have cg := smooth.continuous
  refine boundary.of_submean hf (hΦ.comp cg) ((hb.continuous.comp cg).add (he.comp cg))
    ?_ (h.curve_submean ho joint sq hb smooth cr inside primitive ν)
  intro z hz
  unfold diskPotential
  rw [← same _ (inSlice z hz) (inside z hz), comp_apply, add_assoc, add_comm (f _)]

end Real.LeviMean
