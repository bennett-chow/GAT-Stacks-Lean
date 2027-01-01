/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscQuotient
import OriginalDiscCofactorSources

/-! # Analytic projection lifts with fourth-power radius -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The projection is given by s f = b on local balls.
One fourth-power radius suffices in every complex dimension.
The derivative bounds and the lifts refer to the very same f. -/
def nativeDiscProjectionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] (A C : ℝ), 0 < A → 0 < C →
    ∃ M c : ℝ, 0 < M ∧ c ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {X : Type*} [TopologicalSpace X] (q : X → ℝ) (y : X → E)
      (T : X → OpenPartialHomeomorph X E) (s : X → E → ℂ) (b : X → E → E),
      Continuous q → (∀ x, q x ∈ Ioc (0 : ℝ) 1) → Continuous y →
      (∀ x, x ∈ (T x).source ∧ ball (T x x) (A * q x) ⊆ (T x).target ∧
        nativeDiscSectionData (s x) (b x) (y ∘ (T x).symm) (T x x) A C (q x)) →
      let R := fun x => c * q x ^ 4
      ∃ I : X → E → X, nativeDiscLifts R y I ∧ ∀ x,
        (∀ w ∈ ball (y x) (2 * R x),
          I x w ∈ (T x).source ∧ T x (I x w) ∈ ball (T x x) (A * q x)) ∧
        AnalyticOnNhd ℂ (T x ∘ I x) (ball (y x) (2 * R x)) ∧
        ∃ D : E ≃L[ℂ] E, HasFDerivAt (y ∘ (T x).symm) (D : E →L[ℂ] E) (T x x) ∧
          HasFDerivAt (T x ∘ I x) (D.symm : E →L[ℂ] E) (y x) ∧
          ‖(D.symm : E →L[ℂ] E)‖ ≤ M / q x

open private numerator_identity from OriginalDiscCofactorSources

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem quotient_bounds (s : E → ℂ) (b f : E → E) (x : E) (A C Q : ℝ)
    (hc : 0 < C) (hq : Q ∈ Ioc (0 : ℝ) 1) (h : nativeDiscSectionData s b f x A C Q) :
    AnalyticOnNhd ℂ f (ball x (A * Q)) ∧
    ∀ z ∈ ball x (A * Q), ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ (C ^ 2 + C ^ 4) / Q ^ 2 := by
  obtain ⟨hs, hb, he, _, hu⟩ := h
  let U := ball x (A * Q)
  have hn (z : E) (hz : z ∈ U) : s z ≠ 0 := by
    intro hzero
    have hp := hq.1.trans_le (hu z hz).1
    simp [hzero] at hp
  have hf : AnalyticOnNhd ℂ f U := by
    apply ((hs.inv hn).smul hb).congr isOpen_ball
    intro w hw
    change (s w)⁻¹ • b w = f w
    rw [← (show s w • f w = b w from he hw), inv_smul_smul₀ (hn w hw)]
  refine ⟨hf, ?_⟩
  intro z hz
  let l := fun w => s w ^ 2
  have hl : Q ≤ C * ‖l z‖ := by rw [show l z = s z ^ 2 from rfl, norm_pow]; exact (hu z hz).1
  have hw : l • fderiv ℂ f =ᶠ[𝓝 z] nativeDiscNumerator s b := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hnear : s • f =ᶠ[𝓝 w] b := by
      filter_upwards [isOpen_ball.mem_nhds hw] with p hp
      exact he hp
    exact (numerator_identity s b f w (hs w hw).differentiableAt
      (hf w hw).differentiableAt hnear).symm
  obtain ⟨_, _, hW, hd, hdW⟩ := hu z hz
  exact (native_disc_quotient l (fderiv ℂ f) (nativeDiscNumerator s b) z Q C hq hc hl
    ((hs z hz).pow 2).differentiableAt (hf z hz).fderiv.differentiableAt hw hW hd hdW).2

/-- Use the cofactor at each center and the differentiated
numerator on its whole larger neighborhood. The power parameter
in the analytic radius estimate can now be fixed at one. -/
theorem native_disc_projection : nativeDiscProjectionContract := by
  intro E _ _ _ _ A C hA hC
  obtain ⟨M, hM, hm⟩ := native_disc_minor (E := E) C hC
  obtain ⟨c, hc, hatlas⟩ := native_disc_atlas A M (C ^ 2 + C ^ 4) hA hM (by positivity)
  refine ⟨M, c, hM, hc, ?_⟩
  intro X _ q y T s b hq hp hy hg R
  have hi (x : X) : ∃ D : E ≃L[ℂ] E,
      HasFDerivAt (y ∘ (T x).symm) (D : E →L[ℂ] E) (T x x) ∧
        ‖(D.symm : E →L[ℂ] E)‖ ≤ M / q x := by
    have h := (hg x).2.2
    have hx := mem_ball_self (x := T x x) (mul_pos hA (hp x).1)
    have hf := (quotient_bounds _ _ _ _ _ _ _ hC (hp x) h).1
    obtain ⟨hs, _, he, hdet, hu⟩ := h
    obtain ⟨_, hsc, hw, _⟩ := hu _ hx
    refine hm (s x) (b x) _ _ _ (hs _ hx).differentiableAt (hf _ hx).differentiableAt
      ?_ (hp x) hsc hw hdet
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact he hz
  choose D hD using hi
  have h := hatlas 1 q y T D hq hp hy (by
    intro x
    obtain ⟨hx, ht, hdata⟩ := hg x
    exact ⟨hx, ht, (hD x).1, by simpa only [pow_one] using (hD x).2,
      quotient_bounds _ _ _ _ _ _ _ hC (hp x) hdata⟩)
  obtain ⟨I, hl, hr⟩ := h
  exact ⟨I, hl, fun x => ⟨(hr x).1, (hr x).2.1, D x, (hD x).1, (hr x).2.2, (hD x).2⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projection))

end DifferentialGeometry.PDE.RicciFlow
end
