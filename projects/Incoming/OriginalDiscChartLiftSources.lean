/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartLift
import OriginalDiscOverlapSources

/-! # Common analytic lifts from local projection estimates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Uniform coefficients precede the projection and the
individual local charts. The same lift works for every clock. -/
def nativeDiscAtlasContract : Prop :=
  ∀ (A M L : ℝ), 0 < A → 0 < M → 0 < L →
    ∃ c ∈ Ioc (0 : ℝ) 1,
    ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] [Nontrivial E]
      (n : ℕ) (q : X → ℝ) (y : X → E) (T : X → OpenPartialHomeomorph X E)
      (D : X → E ≃L[ℂ] E),
      Continuous q → (∀ x, q x ∈ Ioc (0 : ℝ) 1) → Continuous y →
      (∀ x, let f := y ∘ (T x).symm
            let U := ball (T x x) (A * q x)
            x ∈ (T x).source ∧ U ⊆ (T x).target ∧
            HasFDerivAt f (D x : E →L[ℂ] E) (T x x) ∧
            ‖((D x).symm : E →L[ℂ] E)‖ ≤ M / q x ^ n ∧
            AnalyticOnNhd ℂ f U ∧
            ∀ z ∈ U, ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ L / q x ^ 2) →
      let R := fun x => c * q x ^ (2 * n + 2)
      ∃ I : X → E → X, nativeDiscLifts R y I ∧
        ∀ x, (∀ w ∈ ball (y x) (2 * R x),
          I x w ∈ (T x).source ∧ T x (I x w) ∈ ball (T x x) (A * q x)) ∧
          AnalyticOnNhd ℂ (T x ∘ I x) (ball (y x) (2 * R x)) ∧
          HasFDerivAt (T x ∘ I x) ((D x).symm : E →L[ℂ] E) (y x)

/-- Make all inverse choices once, with one height power.
The choice of individual charts may be discontinuous. -/
theorem native_disc_atlas : nativeDiscAtlasContract := by
  intro A M L hA hM hL
  obtain ⟨a, c, ha, hc, hr⟩ := native_disc_radius A M L hA hM hL
  refine ⟨c, hc, ?_⟩
  intro X E _ _ _ _ _ n q y T D hq hq' hy hf R
  have hp (x : X) : 0 < R x := mul_pos hc.1 (pow_pos (hq' x).1 _)
  have hloc (x : X) : ∃ I : E → X,
      ContinuousOn I (ball (y x) (2 * R x)) ∧
      (∀ w ∈ ball (y x) (2 * R x), y (I w) = w) ∧
      (∀ᶠ a in 𝓝 x, I (y a) = a) ∧
      (∀ w ∈ ball (y x) (2 * R x), I w ∈ (T x).source ∧ T x (I w) ∈ ball (T x x) (A * q x)) ∧
      AnalyticOnNhd ℂ (T x ∘ I) (ball (y x) (2 * R x)) ∧
      HasFDerivAt (T x ∘ I) ((D x).symm : E →L[ℂ] E) (y x) := by
    obtain ⟨hx, ht, hd, hD, han, h2⟩ := hf x
    obtain ⟨hsub, B, hb⟩ := hr n (q x) (y ∘ (T x).symm) (T x x) (D x) (hq' x) hd hD han h2
    obtain ⟨hcont, hinv, hnear, hmem, hrest⟩ := native_disc_chart_lift y x (T x) (D x) _
      (2 * R x) B hx (mul_pos ha.1 (pow_pos (hq' x).1 _)) (mul_pos zero_lt_two (hp x))
      (hsub.trans ht) hb
    exact ⟨(T x).symm ∘ B.symm, hcont, hinv, hnear,
      fun w hw => ⟨(hmem w hw).1, hsub (hmem w hw).2⟩, hrest⟩
  choose I hI using hloc
  exact ⟨I, ⟨continuous_const.mul (hq.pow _), hp, hy,
    fun x => ⟨(hI x).1, (hI x).2.1, (hI x).2.2.1⟩⟩, fun x => (hI x).2.2.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
