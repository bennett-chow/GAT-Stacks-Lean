/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AffineDiskForm
import RicciFlow.Analysis.Elliptic.ComparisonClock

/-! # Comparing a smooth implicit step with a prescribed flow

The matrices at a point are in one coordinate frame. Both equations use
the same volume density, so it cancels before comparison of the speeds.
-/

open Set Real
open scoped ComplexOrder

namespace Complex

variable {X : Type*} {F D : ℝ × X → ℝ} {ℓ u v : X → ℝ} {n : ℕ}
  {a b r t c d σ η : ℝ}

/-- Local form and log volume equations on a regular locus. The
background has constant and linear coefficients A and B. P belongs
to the class at the start a of the comparison, not at this step. -/
def HasRegularTimeStep (n : ℕ) (b a r t : ℝ) (F D : ℝ × X → ℝ) (ℓ u v : X → ℝ) : Prop :=
  ∀ x, ∃ (γ : (Fin n → ℂ) → ℂ → X) (A B P G : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ),
    (∀ w, γ w 0 = x) ∧ P.PosSemidef ∧ G.PosDef ∧
    IsDiskForm γ ℓ (P - (A + a • B)) ∧ IsDiskForm γ v (G - (A + t • B)) ∧
    v x - u x = (t - r) * (2 * Real.log G.det.re - ρ) ∧
    ∀ s ∈ Ioo 0 b, ∃ W : Matrix (Fin n) (Fin n) ℂ, W.PosDef ∧
      IsDiskForm γ (fun y => F (s, y)) (W - (A + s • B)) ∧
      D (s, x) = 2 * Real.log W.det.re - ρ

/-- Signed difference with the pole. A spatially constant term does
not affect the point of maximum. -/
noncomputable def poleGap (σ d a c : ℝ) (F : ℝ × X → ℝ) (ℓ : X → ℝ)
    (t : ℝ) (v : X → ℝ) (x : X) : ℝ :=
  σ * (v x - c * F (comparisonTime a c t, x)) + d * ℓ x

/-- At a maximum of the signed difference, compare the numerical speed
with the smooth speed at the shifted time. -/
theorem HasRegularTimeStep.rate (step : HasRegularTimeStep n b a r t F D ℓ u v)
    (sign : σ = 1 ∨ σ = -1) (hd : 0 < d) (hc : 0 < c) (scale : d = σ * (c - 1))
    (hr : r < t) (hs : comparisonTime a c t ∈ Ioo 0 b)
    {x : X} (hm : IsMaxOn (poleGap σ d a c F ℓ t v) univ x) :
    σ * ((v x - u x) / (t - r) - D (comparisonTime a c t, x)) ≤
      σ * (2 * n * Real.log c) := by
  obtain ⟨γ, A, B, P, G, ρ, center, hp, hg, pole, node, eq, flow⟩ := step x
  obtain ⟨W, hw, form, speed⟩ := flow _ hs
  have time : t = a + c * (comparisonTime a c t - a) := by
    unfold comparisonTime
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    ring
  have disks := node.comparison center form pole time scale
  have h := Matrix.log_volume_at_contact sign hd.le hc hg hw hp disks hm
  rw [Fintype.card_fin] at h
  rw [eq, mul_div_cancel_left₀ _ (sub_pos.mpr hr).ne', speed]
  linarith

/-- The scaled backward difference has no extra factor of c.
A modulus for the time derivative suffices. -/
theorem HasRegularTimeStep.increment (step : HasRegularTimeStep n b a r t F D ℓ u v)
    (sign : σ = 1 ∨ σ = -1) (hd : 0 < d) (hc : 0 < c) (scale : d = σ * (c - 1))
    (hr : r < t) (hs : comparisonTime a c t ∈ Ioo 0 b)
    {x : X} (hm : IsMaxOn (poleGap σ d a c F ℓ t v) univ x)
    (der : ∀ s ∈ Icc (comparisonTime a c r) (comparisonTime a c t),
      HasDerivAt (fun z => F (z, x)) (D (s, x)) s)
    (osc : ∀ s ∈ Ioo (comparisonTime a c r) (comparisonTime a c t),
      |D (s, x) - D (comparisonTime a c t, x)| < η)
    (small : σ * (2 * n * Real.log c) ≤ η) :
    poleGap σ d a c F ℓ t v x - poleGap σ d a c F ℓ r u x ≤ 2 * η * (t - r) := by
  obtain ⟨s, hs', mvt⟩ := comparisonTime_increment a hc hr
    (f := fun z => F (z, x)) (g := fun z => D (z, x)) der
  have err : σ * (D (comparisonTime a c t, x) - D (s, x)) ≤ η := by
    rcases sign with rfl | rfl <;> linarith [abs_lt.mp (osc s hs')]
  have h := (step.rate sign hd hc scale hr hs hm).trans small
  have cmp : σ * (v x - u x) / (t - r) ≤ 2 * η + σ * D (s, x) := by
    rw [mul_sub, ← mul_div_assoc] at h
    linarith
  unfold poleGap
  linarith [(div_le_iff₀ (sub_pos.mpr hr)).mp cmp, congrArg (σ * ·) mvt]

end Complex
