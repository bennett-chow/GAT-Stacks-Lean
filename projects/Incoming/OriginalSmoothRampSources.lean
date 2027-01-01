/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSmoothRamp
import OriginalSignedTransferSources

/-! # Smooth profiles before the Gaussian factor -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- A common curvature bound before either parameter. Only the
central unit interval contributes an adverse transverse derivative. -/
def nativeRealProfilesContract : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ L R : ℝ, 0 ≤ L → 8 ≤ R →
    ∃ A a b : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      HasCompactSupport A ∧ HasCompactSupport b ∧
      (∀ x, A x ∈ Icc 0 9 ∧ (x ∉ Icc (-5) (L + 5) → A x = 0) ∧
        deriv A x = a x - a (x - L) ∧
        deriv (deriv A) x = deriv a x - deriv a (x - L)) ∧
      (∀ x, a x ∈ Icc 0 1 ∧ |deriv a x| ≤ B ∧ (|x| ≤ 4 → a x = 1) ∧
        (5 < |x| → a x = 0 ∧ deriv a x = 0)) ∧
      ∀ y, b y ∈ Icc 0 1 ∧ (R + 3 < |y| → b y = 0) ∧
        (|y| ≤ 4 → 1 / 2 ≤ b y) ∧ -(2 * B / R) ≤ deriv (deriv b) y ∧
        (1 < |y| → 0 ≤ deriv (deriv b) y)

private def stepData (ρ σ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ x, σ x ∈ Icc 0 1 ∧ deriv σ x ∈ Icc 0 B ∧
    (x ≤ 0 → ρ x = 0 ∧ σ x = 0) ∧ (1 ≤ x → ρ x = x - 1 + ρ 1 ∧ σ x = 1) ∧
    (x ∉ Icc 0 1 → deriv σ x = 0)

private lemma band_estimates {ρ σ : ℝ → ℝ} {B : ℝ} (h : stepData ρ σ B)
    (hm : Monotone σ) (hs : ContDiff ℝ ∞ σ) :
    let a := fun x => σ (x + 5) - σ (x - 4)
    ∀ x, a x ∈ Icc 0 1 ∧ |deriv a x| ≤ B ∧ (|x| ≤ 4 → a x = 1) ∧
      (5 < |x| → a x = 0 ∧ deriv a x = 0) := by
  intro a x
  have hd : deriv a x = deriv σ (x + 5) - deriv σ (x - 4) := by
    have hd := hs.differentiable (by simp)
    unfold a
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_comp_add_const, deriv_comp_sub_const]
  obtain ⟨hp, hp', hp0, hp1, hp2⟩ := h (x + 5)
  obtain ⟨hq, hq', hq0, hq1, hq2⟩ := h (x - 4)
  rw [hd]
  unfold a
  refine ⟨⟨sub_nonneg.mpr (hm (by linarith)), (sub_le_self _ hq.1).trans hp.2⟩,
    abs_le.mpr ⟨by linarith only [hp'.1, hq'.2], by linarith only [hp'.2, hq'.1]⟩, ?_, ?_⟩
  · intro ht
    obtain ⟨hl, hr⟩ := abs_le.mp ht
    rw [(hp1 (by linarith)).2, (hq0 (by linarith)).2, sub_zero]
  · intro ht
    rcases lt_abs.mp ht with hx | hx
    · rw [(hp1 (by linarith)).2, (hq1 (by linarith)).2,
        hp2 (fun hh => by linarith [hh.2]), hq2 (fun hh => by linarith [hh.2])]
      simp
    · rw [(hp0 (by linarith)).2, (hq0 (by linarith)).2,
        hp2 (fun hh => by linarith [hh.1]), hq2 (fun hh => by linarith [hh.1])]
      simp

private lemma longitudinal_profile {ρ σ : ℝ → ℝ} {B L : ℝ}
    (h : stepData ρ σ B) (hp : ContDiff ℝ ∞ ρ) (hs : ContDiff ℝ ∞ σ) (he : deriv ρ = σ)
    (hb : ∀ x y, x ≤ y → 0 ≤ ρ y - ρ x ∧ ρ y - ρ x ≤ y - x)
    (hm : ∀ d : ℝ, 0 ≤ d → Monotone (fun x => ρ (x + d) - ρ x)) (hl : 0 ≤ L) :
    let J := fun x => ρ (x + 5) - ρ (x - 4)
    let A := fun x => J x - J (x - L)
    let a := fun x => σ (x + 5) - σ (x - 4)
    ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
    ∀ x, A x ∈ Icc 0 9 ∧ (x ∉ Icc (-5) (L + 5) → A x = 0) ∧
      deriv A x = a x - a (x - L) ∧
      deriv (deriv A) x = deriv a x - deriv a (x - L) := by
  intro J A a
  have hj : ContDiff ℝ ∞ J := by unfold J; fun_prop
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hd : deriv J = a := by
    funext x
    have hp' := hp.differentiable (by simp)
    unfold J a
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_comp_add_const, deriv_comp_sub_const, he]
  have hdiff (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      deriv (fun x => f x - f (x - L)) = fun x => deriv f x - deriv f (x - L) := by
    funext x
    have hf' := hf.differentiable (by simp)
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_comp_sub_const]
  have he' : deriv A = fun x => a x - a (x - L) := by
    unfold A
    rw [hdiff J hj, hd]
  have hzero (x : ℝ) (hx : x ≤ -5) : J x = 0 := by
    unfold J
    rw [((h (x + 5)).2.2.1 (by linarith)).1,
      ((h (x - 4)).2.2.1 (by linarith)).1, sub_self]
  have htop (x : ℝ) (hx : 5 ≤ x) : J x = 9 := by
    unfold J
    rw [((h (x + 5)).2.2.2.1 (by linarith)).1,
      ((h (x - 4)).2.2.2.1 (by linarith)).1]
    ring
  have hsup (x : ℝ) (hx : x ∉ Icc (-5) (L + 5)) : A x = 0 := by
    unfold A
    rcases not_and_or.mp hx with hx | hx
    · rw [hzero _ (by linarith), hzero _ (by linarith), sub_self]
    · rw [htop _ (by linarith), htop _ (by linarith), sub_self]
  have mono : Monotone J := by
    intro x y hxy
    have h' := hm 9 (by norm_num) (show x - 4 ≤ y - 4 by linarith)
    dsimp only at h'
    rw [show x - 4 + 9 = x + 5 by ring, show y - 4 + 9 = y + 5 by ring] at h'
    exact h'
  refine ⟨by unfold A; fun_prop, HasCompactSupport.intro isCompact_Icc hsup, ?_⟩
  intro x
  refine ⟨⟨sub_nonneg.mpr (mono (sub_le_self _ hl)), ?_⟩, hsup x, congrFun he' x, ?_⟩
  · have h1 := (hb (x - 4) (x + 5) (by linarith)).2
    have h2 := (hb (x - L - 4) (x - L + 5) (by linarith)).1
    unfold A J
    linarith only [h1, h2]
  · rw [he', hdiff a ha]

private lemma transverse_profile {ρ σ : ℝ → ℝ} {B R : ℝ}
    (h : stepData ρ σ B) (hp : ContDiff ℝ ∞ ρ) (hs : ContDiff ℝ ∞ σ) (he : deriv ρ = σ)
    (hb : ∀ x y, x ≤ y → 0 ≤ ρ y - ρ x ∧ ρ y - ρ x ≤ y - x)
    (hm : ∀ d : ℝ, 0 ≤ d → Monotone (fun x => ρ (x + d) - ρ x)) (hr : 8 ≤ R) :
    let S := R + 2
    let b := fun y => (ρ (y + S) - ρ y - (ρ y - ρ (y - S))) / S
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
    ∀ y, b y ∈ Icc 0 1 ∧ (R + 3 < |y| → b y = 0) ∧
      (|y| ≤ 4 → 1 / 2 ≤ b y) ∧ -(2 * B / R) ≤ deriv (deriv b) y ∧
      (1 < |y| → 0 ≤ deriv (deriv b) y) := by
  intro S b
  have hs0 : 0 < S := by unfold S; linarith
  have hs1 : 10 ≤ S := by unfold S; linarith
  let T := fun (f : ℝ → ℝ) y => (f (y + S) - f y - (f y - f (y - S))) / S
  have dt (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : deriv (T f) = T (deriv f) := by
    have hf' := hf.differentiable (by simp)
    funext y
    unfold T
    rw [deriv_div_const, deriv_fun_sub, deriv_fun_sub, deriv_fun_sub,
      deriv_comp_add_const, deriv_comp_sub_const] <;> fun_prop
  have hd : deriv (deriv b) = T (deriv σ) := by
    change deriv (deriv (T ρ)) = _
    rw [dt ρ hp, he, dt σ hs]
  have hz (y : ℝ) (hy : R + 3 < |y|) : b y = 0 := by
    unfold b
    rcases lt_abs.mp hy with ht | ht
    · rw [((h (y + S)).2.2.2.1 (by unfold S; linarith)).1,
        ((h y).2.2.2.1 (by linarith)).1,
        ((h (y - S)).2.2.2.1 (by unfold S; linarith)).1]
      ring
    · rw [((h (y + S)).2.2.1 (by unfold S; linarith)).1,
        ((h y).2.2.1 (by linarith)).1,
        ((h (y - S)).2.2.1 (by unfold S; linarith)).1]
      simp
  refine ⟨by unfold b; fun_prop, HasCompactSupport.intro
    (isCompact_Icc (a := -(R + 3)) (b := R + 3))
    (fun y hy => hz y (lt_of_not_ge (fun h' => hy (abs_le.mp h')))), ?_⟩
  intro y
  rw [hd]
  have hd₁ := (h (y + S)).2.1.1
  have hd₂ := (h (y - S)).2.1.1
  have hd₃ := (h y).2.1.2
  refine ⟨⟨?_, ?_⟩, hz y, ?_, ?_, ?_⟩
  · have hh := hm S hs0.le (show y - S ≤ y by linarith)
    dsimp only at hh
    rw [sub_add_cancel] at hh
    exact div_nonneg (sub_nonneg.mpr hh) hs0.le
  · apply (div_le_iff₀ hs0).mpr
    linarith only [(hb y (y + S) (by linarith)).2, (hb (y - S) y (by linarith)).1]
  · intro ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    have hz0 := ((h 0).2.2.1 le_rfl).1
    have hp1 : 0 ≤ ρ 1 := by linarith only [hz0, (hb 0 1 zero_le_one).1]
    unfold b
    rw [((h (y + S)).2.2.2.1 (by linarith)).1, ((h (y - S)).2.2.1 (by linarith)).1]
    apply (le_div_iff₀ hs0).mpr
    rcases le_total y 0 with hy | hy
    · rw [((h y).2.2.1 hy).1]
      linarith
    · linarith only [hu, hp1, hz0, hs1, (hb 0 y hy).2]
  · have h0 : 0 ≤ B := (h y).2.1.1.trans hd₃
    have hc : 2 * B / S ≤ 2 * B / R :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by unfold S; linarith)
    refine (neg_le_neg hc).trans ?_
    unfold T
    rw [← neg_div, div_le_div_iff_of_pos_right hs0]
    linarith only [hd₁, hd₂, hd₃]
  · intro ht
    have hy : y ∉ Icc (0 : ℝ) 1 := fun hh =>
      (not_le.mpr ht) (by rw [abs_of_nonneg hh.1]; exact hh.2)
    unfold T
    rw [(h y).2.2.2.2 hy]
    exact div_nonneg (by linarith only [hd₁, hd₂]) hs0.le

/-- Both profiles use the same transition. The bands can overlap,
and the transverse central lower bound includes width eight. -/
theorem native_real_profiles : nativeRealProfilesContract := by
  obtain ⟨B, ρ, σ, hB, hp, hs, he, hmon, h, hb, hm⟩ := native_smooth_ramp
  refine ⟨B, hB, ?_⟩
  intro L R hl hr
  obtain ⟨hA, hAc, hA'⟩ := longitudinal_profile h hp hs he hb hm hl
  obtain ⟨ht, htc, ht'⟩ := transverse_profile h hp hs he hb hm hr
  refine ⟨_, fun x => σ (x + 5) - σ (x - 4), _, hA, by fun_prop, ht, hAc, htc, hA',
    band_estimates h hmon hs, ht'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_real_profiles))

end DifferentialGeometry.PDE.RicciFlow
end
