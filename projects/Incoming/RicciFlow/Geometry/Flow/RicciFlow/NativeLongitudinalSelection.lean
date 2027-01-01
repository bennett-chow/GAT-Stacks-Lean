/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLongitudinalHeat

/-! # Selecting clocks and tests before the base point -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The same deficit controls every proper action and all allowed lags.
The exceptional set is taken before the choices of length and lag. -/
def nativeLongitudinalControl (T l : ℝ) (r lam : ℕ → ℝ) (w : ℕ → ℝ → ℝ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo 0 l), y ∈ Ioo 0 l ∧
    ∃ (C : ℝ) (d : ℕ → ℝ), 1 ≤ C ∧ (∀ i, d i ∈ Icc (0 : ℝ) 1) ∧ Tendsto d atTop (𝓝 1) ∧
      (∀ {E : ℕ → ℝ → ℝ} {J : ℕ → ℝ → ℝ → ℝ},
        longitudinalHeatBounds r w T y E J → ∀ i,
          (∀ t ∈ Ioo (r i) T, d i ^ 2 ≤ E i t ∧ E i t ≤ 1) ∧
          ∀ b c, r i < b → b < c → c < T → 2 * J i b c ≤ 1 - d i ^ 2) ∧
      ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ q ∈ Icc (lam i / 32) (lam i / 16), ∀ z ∈ Icc 0 L,
        y + z * √q ≤ l ∧
        |(w i (y + z * √q) - w i y) / √q - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- The origin of each test is retained by the relation base.
The two eventual hypotheses need only hold close to the terminal time. -/
def nativeLongitudinalSelectionContract {X Q : Type*} [MetricSpace Q]
    (p : X → Q) (Y F : Type*) : Prop :=
  ∀ (a T l : ℝ) (γ : ℝ → X) (H : ℝ → F → X → ℝ)
    (unit : ℝ → F → Prop) (base : ℝ → Y → F → Prop),
    a < T → 0 < l →
    (∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, dist (p (γ x)) (p (γ y)) = |x - y|) →
    (∀ᶠ s in 𝓝[<] T, ∀ f, unit s f → ∀ x y, dist (H s f x) (H s f y) ≤ dist (p x) (p y)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ z f, unit t f ∧ base t z f ∧
      ∀ y, |H t f y - dist (p x) (p y)| ≤ ε) →
    ∃ (r lam : ℕ → ℝ) (v : ℕ → Y) (f : ℕ → F),
      let w := fun i t => H (r i) (f i) (γ t)
      StrictMono r ∧ Tendsto r atTop (𝓝 T) ∧ Tendsto lam atTop (𝓝 0) ∧
      (∀ i, r i ∈ Ioo a T ∧ unit (r i) (f i) ∧ base (r i) (v i) (f i) ∧
        0 < lam i ∧ lam i < (T - r i) / 4 ∧ lam (i + 1) < lam i / 4) ∧
      (∀ i, LipschitzOnWith 1 (w i) (Icc 0 l) ∧
        l - ((1 : ℝ) / 4) ^ (i + 1) ≤ w i l - w i 0) ∧
      nativeLongitudinalControl T l r lam w

open private diagonal_clocks separated_scales from RicciFlow.Analysis.LongitudinalWitnesses

/-- Approximate distance from the first endpoint within half the
allowed deficit, simultaneously at both endpoints. -/
theorem native_longitudinal_selection {X Q : Type*} [MetricSpace Q]
    (p : X → Q) (Y F : Type*) : nativeLongitudinalSelectionContract p Y F := by
  intro a T l γ H unit base ha hl hγ hunit htest
  let ε := fun i : ℕ => ((1 : ℝ) / 4) ^ (i + 1) / 2
  have h (i : ℕ) : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo a T ∧
      ∃ z f, unit s f ∧ base s z f ∧
        LipschitzOnWith 1 (fun t => H s f (γ t)) (Icc 0 l) ∧
        l - ((1 : ℝ) / 4) ^ (i + 1) ≤ H s f (γ l) - H s f (γ 0) := by
    filter_upwards [Ioo_mem_nhdsLT ha, hunit, htest (ε i) (by unfold ε; positivity)]
      with s hs hu ht
    obtain ⟨z, f, hf, hz, he⟩ := ht (γ 0)
    refine ⟨hs, z, f, hf, hz, ?_, ?_⟩
    · apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      rw [NNReal.coe_one, one_mul, Real.dist_eq x y, ← hγ x hx y hy]
      exact hu f hf _ _
    · have h₀ := (abs_le.mp (he (γ 0))).2
      have h₁ := (abs_le.mp (he (γ l))).1
      rw [dist_self, sub_zero] at h₀
      rw [hγ 0 ⟨le_rfl, hl.le⟩ l ⟨hl.le, le_rfl⟩, zero_sub, abs_neg, abs_of_pos hl] at h₁
      unfold ε at h₀ h₁
      linarith only [h₀, h₁]
  obtain ⟨r, hr, hT, hg⟩ := diagonal_clocks _ h
  choose v f hf hv hw using fun i => (hg i).2
  obtain ⟨lam, ht, hsep⟩ := separated_scales hr (fun i => (hg i).1.2) hT
  refine ⟨r, lam, v, f, hr, hT, ht, fun i => ⟨(hg i).1, hf i, hv i, hsep i⟩, hw, ?_⟩
  let w := fun i y => H (r i) (f i) (γ y)
  have hsec := simultaneous_longitudinal_secants (w := w) hl
    (fun i => (hw i).1) (fun i => (hw i).2)
  unfold nativeLongitudinalControl
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hsec] with y hy hsy
  obtain ⟨C, ρ, hC, hρ, hyρ, hs⟩ := hsy
  obtain ⟨d, hd, hdt, hmass⟩ := longitudinal_mass_action (a := r) (T := T) hρ hs
  exact ⟨hy, C, d, hC, hd, hdt, hmass,
    longitudinal_lag_alignment ht (fun i => (hsep i).1) hC hρ hyρ hs⟩

end DifferentialGeometry.PDE.RicciFlow
end
