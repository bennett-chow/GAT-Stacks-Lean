/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import OutgoingBarrier
import OutgoingContact

/-! # A fixed measure for the outgoing volumes

The two gauge identities determine the background at contact. Only the
lower bound against the outgoing ambient form is allowed to degenerate
on slabs approaching the singular time.
-/

open Filter Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

private local instance : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

private lemma excess_eq {X : Type*} (F U P : X → ℝ) (s C : ℝ) :
    (fun y => F y - U y - (2 * P y + C) * s) =
      fun y => 1 * F y + (-1) * U y + (-2 * s) * P y + (-C * s) := by
  funext y
  ring

private lemma background_estimate
    (β Θ ρplus ρminus ω₁ : DifferentialForm II N 2) (F U P : N → ℝ)
    {c A B s : ℝ} (C : ℝ) (hB : 0 ≤ B) (hs : 0 < s) (hsc : 2 * s * A ≤ B * c)
    (hF : ContMDiff II 𝓘(ℝ) ∞ F) (hU : ContMDiff II 𝓘(ℝ) ∞ U) (hP : ContMDiff II 𝓘(ℝ) ∞ P)
    (hΘ : Θ = β + manifoldDdc JJ U hU) (hρ : manifoldDdc JJ P hP = ρplus - ρminus)
    (hω : ω₁ = β - (2 * s) • ρplus + manifoldDdc JJ F hF)
    {x : N} (hb : SemiposAt β x) (hi : SemiposAt (Θ - c • β) x)
    (hr : SemiposAt (ρminus + A • β) x)
    (hu : ContMDiff II 𝓘(ℝ) ∞ (fun y => F y - U y - (2 * P y + C) * s)) :
    SemiposAt ((1 + B) • Θ - (ω₁ - manifoldDdc JJ _ hu)) x := by
  revert hu
  rw [excess_eq]
  intro hu v
  have hi' := hi v
  have hr' := hr v
  rw [form_sub_apply, form_smul_apply, hΘ, form_add_apply] at hi'
  rw [form_add_apply, form_smul_apply] at hr'
  rw [form_sub_apply, form_smul_apply, form_sub_apply,
    manifoldDdc_affine₃_apply hF hU hP 1 (-1) (-2 * s) (-C * s) hu, hρ, form_sub_apply,
    hω, form_add_apply, form_sub_apply, form_smul_apply, hΘ, form_add_apply]
  linarith only [mul_nonneg hB hi', mul_nonneg (mul_pos two_pos hs).le hr',
    mul_nonneg (sub_nonneg.mpr hsc) (hb v)]

/-- On the same smooth open set and with the same scalar gauge, pass from
the terminal determinant bound, the two horizontal estimates, the initial
trace and the proper-time comparisons to a fixed finite measure. -/
theorem outgoing_volume_of_forms [MeasurableSpace N]
    (μ : ℝ → Measure N) (Ωplus Ωminus : Measure N) [IsFiniteMeasure Ωminus]
    (β Θ ρplus ρminus H : DifferentialForm II N 2) (ω₁ : ℝ → DifferentialForm II N 2)
    (U P ℓ R : N → ℝ) (F V W : ℝ → N → ℝ) (ε : ℝ → ℝ)
    {T c A L L₀ R₀ : ℝ} (hT : 0 < T) (hc : 0 < c) (hA : 0 ≤ A) (hL₀ : 0 ≤ L₀)
    (hU : ContMDiff II 𝓘(ℝ) ∞ U) (hP : ContMDiff II 𝓘(ℝ) ∞ P) (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ)
    (hsm : ∀ s ∈ Ioo 0 T, ContMDiff II 𝓘(ℝ) ∞ (F s))
    (hΘ : Θ = β + manifoldDdc JJ U hU) (hρ : manifoldDdc JJ P hP = ρplus - ρminus)
    (hω : ∀ s (hs : s ∈ Ioo 0 T), ω₁ s = β - (2 * s) • ρplus + manifoldDdc JJ (F s) (hsm s hs))
    (hΘpos : IsReal11 Θ ∧ ∀ y, PosAt Θ y)
    (hωpos : ∀ s ∈ Ioo 0 T, IsReal11 (ω₁ s) ∧ ∀ y, PosAt (ω₁ s) y)
    (hb : ∀ y, SemiposAt β y) (hi : ∀ y, SemiposAt (Θ - c • β) y)
    (hr : ∀ y, SemiposAt (ρminus + A • β) y)
    (hR : ∀ y, 0 ≤ R y ∧ R y ≤ R₀)
    (hvol : ∀ s ∈ Ioo 0 T, ∀ y,
      Real.exp (V s y / 2 - P y) = volumeRatio (ω₁ s) Θ y * R y)
    (hmin : ∀ y, L ≤ P y) (hn : ∀ y, ℓ y ≤ 0) (hk : ∀ r, IsCompact {y | r ≤ ℓ y})
    (hlog : ∀ y, SemiposAt (manifoldDdc JJ ℓ hl + L₀ • H) y)
    (hslab : ∀ a t, 0 < a → a < t → t < T → ∃ d : ℝ, 0 < d ∧
      ∀ s ∈ Ioc a t, ∀ y, SemiposAt (ω₁ s - d • H) y)
    (reg : ∀ a t, 0 < a → a < t → t < T →
      ContinuousOn (fun p : ℝ × N => F p.1 p.2) (Icc a t ×ˢ univ) ∧
      ∃ M : ℝ, ∀ s ∈ Icc a t, ∀ y, F s y - U y ≤ M)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ a in 𝓝[>] 0, ∀ x, |F a x - U x| ≤ ε a)
    (hF : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => F s x) (V t x) t)
    (hV : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => V s x) (W t x) t)
    (time : ∀ x t, t ∈ Ioo 0 T → ∀ a ∈ Ioo 0 t,
      W t x ≤ 2 * (Module.finrank ℂ E : ℝ) / (t - a))
    (hratio : Ωminus = Ωplus.withDensity (fun x => ENNReal.ofReal (Real.exp (P x))))
    (scalar : ∀ᶠ t in 𝓝[>] 0, μ t = Ωplus.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (V t x / 2) / ((Module.finrank ℂ E).factorial : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ IsFiniteMeasure (ENNReal.ofReal c • Ωminus) ∧
      ∀ᶠ t in 𝓝[>] 0, μ t ≤ ENNReal.ofReal c • Ωminus := by
  let n := Module.finrank ℂ E
  let B := 2 * T * A / c
  let C₁ := (1 + B) ^ n * R₀
  let C := 2 * (|C₁| + |L|)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (mul_pos two_pos hT).le hA) hc.le
  have hC : C₁ < Real.exp (C / 2) := by
    have h := Real.add_one_le_exp (C / 2)
    dsimp only [C] at h ⊢
    linarith only [h, le_abs_self C₁, abs_nonneg L]
  let u := fun s y => F s y - U y - (2 * P y + C) * s
  have hu : ∀ s ∈ Ioo 0 T, ContMDiff II 𝓘(ℝ) ∞ (u s) := by
    intro s hs
    dsimp only [u]
    rw [excess_eq]
    exact contMDiff_affine₃ (hsm s hs) hU hP _ _ _ _
  have hback : ∀ s (hs : s ∈ Ioo 0 T), ∀ y,
      SemiposAt ((1 + B) • Θ - (ω₁ s - manifoldDdc JJ (u s) (hu s hs))) y := by
    intro s hs y
    have hsc : 2 * s * A ≤ B * c := by
      dsimp only [B]
      rw [div_mul_cancel₀ _ hc.ne']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le two_pos.le) hA
    exact background_estimate β Θ ρplus ρminus (ω₁ s) (F s) U P C hB hs.1 hsc (hsm s hs) hU hP
      hΘ hρ (hω s hs) (hb y) (hi y) (hr y) (hu s hs)
  have hpole : ∀ a t, 0 < a → a < t → t < T → ∃ K : ℝ,
      ∀ s ∈ Ioc a t, ∀ y, SemiposAt (manifoldDdc JJ ℓ hl + K • ω₁ s) y := by
    intro a t ha hat ht
    obtain ⟨d, hd, hlow⟩ := hslab a t ha hat ht
    refine ⟨L₀ / d, ?_⟩
    intro s hs y v
    have h₁ := hlog y v
    have h₂ := hlow s hs y v
    rw [form_add_apply, form_smul_apply] at h₁ ⊢
    rw [form_sub_apply, form_smul_apply] at h₂
    have h₃ := congrArg (fun z : ℝ => z * H y ![v, JJ y v]) (div_mul_cancel₀ L₀ hd.ne')
    linarith only [h₁, mul_nonneg (div_nonneg hL₀ hd.le) h₂, h₃]
  have contact := outgoing_contact_estimate ω₁ Θ u V P ℓ R (add_pos_of_pos_of_nonneg one_pos hB)
    hl hu hΘpos.1 hΘpos.2 hωpos hR hvol hback hpole
  refine ⟨Real.exp (C / 2 + n) / (n.factorial : ℝ), by positivity,
    outgoing_domination_of_contact μ Ωplus Ωminus n T C C₁ L hT U P ℓ F V W ε
    hC hmin hl.continuous hn hk hε initial hF hV time hratio scalar ?_ contact⟩
  intro a t ha hat ht
  obtain ⟨hreg, M, hM⟩ := reg a t ha hat ht
  refine ⟨(hreg.sub (hU.continuous.comp continuous_snd).continuousOn).sub
    (((continuous_const.mul (hP.continuous.comp continuous_snd)).add continuous_const).mul
      continuous_fst).continuousOn, M, ?_⟩
  intro s hs y
  have hpos : 0 ≤ 2 * P y + C := by
    dsimp only [C]
    linarith only [hmin y, neg_le_abs L, abs_nonneg C₁]
  exact (sub_le_self _ (mul_nonneg hpos (ha.le.trans hs.1))).trans (hM s hs y)

end MMPCheck.Projective
