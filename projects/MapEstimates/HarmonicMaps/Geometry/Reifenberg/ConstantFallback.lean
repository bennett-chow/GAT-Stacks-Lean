/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.CoherenceDini

/-!
# Constant coarse planes and the actual coherence integral

Strict query windows isolate the fine scales and make coherence exactly zero
above A times the fallback cap. An arbitrary positive fine endpoint gives
the exact logarithmic band cost; the original and halved endpoints are thin
specializations. Extended integrals allow zero cutoff and infinite fine
cost. Source: working2026-10-26-v81, Chapter6,
`l:reifenberg:constant_fallback_dini`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Below τ/A the original coherence depends only on the actual fine queries.
The equality assumption is required only on positive, strictly admissible
queries in D, below both τ and the original upper scale two. -/
theorem coherenceError_eq_of_eq_on_fine_scales
    {D : Set E} {c : E → ℝ} {L L' : E → ℝ → AffineSubspace ℝ E}
    {x : E} {r A τ : ℝ} (hr : 0 < r) (hA : 0 < A) (hrτ : r ≤ τ / A)
    (heq : ∀ y ∈ D, ∀ s, 0 < s → c y < s → s < τ → s < 2 → L y s = L' y s) :
    coherenceError D c L x r A = coherenceError D c L' x r A := by
  have hAr : A * r ≤ τ := by
    have h := (le_div_iff₀ hA).mp hrτ
    simpa only [mul_comm] using h
  unfold coherenceError
  refine iSup_congr fun y₁ => iSup_congr fun hy₁ =>
    iSup_congr fun y₂ => iSup_congr fun hy₂ =>
    iSup_congr fun s₁ => iSup_congr fun s₂ =>
    iSup_congr fun hl₁ => iSup_congr fun hh₁ =>
    iSup_congr fun hl₂ => iSup_congr fun hh₂ => ?_
  have hs₁ : 0 < s₁ := (div_pos hr hA).trans ((le_max_right _ _).trans_lt hl₁)
  have hs₂ : 0 < s₂ := (div_pos hr hA).trans ((le_max_right _ _).trans_lt hl₂)
  rw [heq y₁ hy₁.2 s₁ hs₁ ((le_max_left _ _).trans_lt hl₁)
      ((hh₁.trans_le (min_le_left _ _)).trans_le hAr)
      (hh₁.trans_le (min_le_right _ _)),
    heq y₂ hy₂.2 s₂ hs₂ ((le_max_left _ _).trans_lt hl₂)
      ((hh₂.trans_le (min_le_left _ _)).trans_le hAr)
      (hh₂.trans_le (min_le_right _ _))]

/-- A common fallback plane makes the actual coherence vanish at and above
Aτ. Neither positivity of the base radius nor nonemptiness of clipped planes
is needed: every permitted term compares a set with itself. -/
theorem coherenceError_eq_zero_of_constant_fallback
    {D : Set E} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
    (P : AffineSubspace ℝ E) {x : E} {r A τ : ℝ}
    (hA : 0 < A) (hrτ : A * τ ≤ r)
    (hconstant : ∀ y ∈ D, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    coherenceError D c L x r A = 0 := by
  have hτr : τ ≤ r / A := by
    apply (le_div_iff₀ hA).mpr
    simpa only [mul_comm] using hrτ
  apply le_antisymm _ zero_le
  unfold coherenceError
  refine iSup_le fun y₁ => iSup_le fun hy₁ =>
    iSup_le fun y₂ => iSup_le fun hy₂ =>
    iSup_le fun s₁ => iSup_le fun s₂ =>
    iSup_le fun hl₁ => iSup_le fun hh₁ =>
    iSup_le fun hl₂ => iSup_le fun hh₂ => ?_
  rw [hconstant y₁ hy₁.2 s₁
      (hτr.trans ((le_max_right _ _).trans hl₁.le))
      (hh₁.trans_le (min_le_right _ _)),
    hconstant y₂ hy₂.2 s₂
      (hτr.trans ((le_max_right _ _).trans hl₂.le))
      (hh₂.trans_le (min_le_right _ _))]
  simp only [hausdorffEDist_self, ENNReal.zero_div, le_refl]

end Reifenberg

namespace IsReifenbergSubspaceFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Any positive chosen fine endpoint below Aτ gives the exact logarithmic
coarse-window cost. No finite fine-integral or positive original cutoff is needed. -/
theorem lintegral_sq_coherenceError_le_cutoff_add_log_window
    (hδ : (δ : ℝ) ≤ 1 / 4) (P : AffineSubspace ℝ E)
    {x : E} {A τ ρ : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hρ : 0 < ρ) (hρtop : ρ ≤ A * τ)
    (hconstant : ∀ y ∈ ball (0 : E) 1, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    (∫⁻ s in Icc (c x) 2, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
    (∫⁻ s in Icc (c x) ρ,
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) +
      ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log ((A * τ) / ρ)) := by
  classical
  let μ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)
  let f : ℝ → ℝ≥0∞ := fun s =>
    Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
  let C : ℝ≥0∞ := ENNReal.ofReal (16 * (δ : ℝ) ^ 2)
  have hA0 : 0 < A := by linarith
  have ha : 0 < ρ := hρ
  have hab : ρ ≤ A * τ := hρtop
  have hsub : Icc (c x) 2 ⊆ Icc (c x) ρ ∪ Icc (max (c x) ρ) 2 := by
    intro s hs
    by_cases hsτ : s ≤ ρ
    · exact Or.inl ⟨hs.1, hsτ⟩
    · exact Or.inr ⟨max_le hs.1 (le_of_not_ge hsτ), hs.2⟩
  have hbound (s : ℝ) (hs : s ∈ Icc (max (c x) ρ) 2) :
      f s ≤ (Icc ρ (A * τ)).indicator (fun _ => C) s := by
    by_cases hsb : s ≤ A * τ
    · have hsmem : s ∈ Icc ρ (A * τ) :=
        ⟨(le_max_right _ _).trans hs.1, hsb⟩
      rw [Set.indicator_of_mem hsmem]
      have he := hF.coherenceError_le hδ hx
        (ha.trans_le ((le_max_right _ _).trans hs.1))
        ((le_max_left _ _).trans hs.1) hA hAmax
      have hh := pow_le_pow_left₀ zero_le he 2
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * (δ : ℝ))] at hh
      apply hh.trans_eq
      change ENNReal.ofReal ((4 * (δ : ℝ)) ^ 2) = ENNReal.ofReal (16 * (δ : ℝ) ^ 2)
      congr 1
      ring
    · have hz := Reifenberg.coherenceError_eq_zero_of_constant_fallback
        (c := c) (L := L) (x := x) (r := s) P hA0 (le_of_not_ge hsb) hconstant
      simp only [f, hz, zero_pow (by norm_num : 2 ≠ 0), zero_le]
  have htail : (∫⁻ s in Icc (max (c x) ρ) 2, f s ∂μ) ≤
      ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log ((A * τ) / ρ)) := by
    calc
      (∫⁻ s in Icc (max (c x) ρ) 2, f s ∂μ) ≤
          ∫⁻ s in Icc (max (c x) ρ) 2,
            (Icc ρ (A * τ)).indicator (fun _ => C) s ∂μ :=
        setLIntegral_mono' measurableSet_Icc hbound
      _ ≤ ∫⁻ s, (Icc ρ (A * τ)).indicator (fun _ => C) s ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = C * μ (Icc ρ (A * τ)) := by
        rw [lintegral_indicator measurableSet_Icc, lintegral_const,
          Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log ((A * τ) / ρ)) := by
        rw [show μ (Icc ρ (A * τ)) =
          ENNReal.ofReal (Real.log ((A * τ) / ρ)) from
          volume_withDensity_inv_Icc ha hab]
        dsimp only [C]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (δ : ℝ) ^ 2)]
  exact ((lintegral_mono_set hsub (f := f) (μ := μ)).trans
    (lintegral_union_le _ _ _)).trans (add_le_add le_rfl htail)

/-- The original fine endpoint τ/A, retaining its exact public signature. -/
theorem lintegral_sq_coherenceError_le_fine_add_log_window
    (hδ : (δ : ℝ) ≤ 1 / 4) (P : AffineSubspace ℝ E)
    {x : E} {A τ : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hτ : 0 < τ)
    (hconstant : ∀ y ∈ ball (0 : E) 1, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    (∫⁻ s in Icc (c x) 2, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
    (∫⁻ s in Icc (c x) (τ / A),
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) +
      ENNReal.ofReal (32 * (δ : ℝ) ^ 2 * Real.log A) := by
  have hA0 : 0 < A := by linarith
  have ha : 0 < τ / A := div_pos hτ hA0
  have hab : τ / A ≤ A * τ := by
    calc
      τ / A ≤ τ := div_le_self hτ.le (by linarith)
      _ ≤ A * τ := by nlinarith
  have hlog : Real.log ((A * τ) / (τ / A)) = 2 * Real.log A := by
    rw [show (A * τ) / (τ / A) = A * A by field_simp [hA0.ne', hτ.ne'],
      Real.log_mul hA0.ne' hA0.ne']
    ring
  have h := hF.lintegral_sq_coherenceError_le_cutoff_add_log_window
    hδ P hx hA hAmax ha hab hconstant
  rw [hlog] at h
  convert h using 1
  congr 2
  ring

/-- Halving the fine endpoint charges one extra fixed logarithmic band, with
cost 16δ²log(2A²), independently of τ and the original cutoff. -/
theorem lintegral_sq_coherenceError_le_half_fine_add_log_window
    (hδ : (δ : ℝ) ≤ 1 / 4) (P : AffineSubspace ℝ E)
    {x : E} {A τ : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hτ : 0 < τ)
    (hconstant : ∀ y ∈ ball (0 : E) 1, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    (∫⁻ s in Icc (c x) 2, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
    (∫⁻ s in Icc (c x) (τ / (2 * A)),
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) +
      ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) := by
  have hA0 : 0 < A := by linarith
  have ha : 0 < τ / (2 * A) := by positivity
  have hab : τ / (2 * A) ≤ A * τ := by
    calc
      τ / (2 * A) ≤ τ := div_le_self hτ.le (by linarith)
      _ ≤ A * τ := by nlinarith
  have hratio : (A * τ) / (τ / (2 * A)) = 2 * A ^ 2 := by
    field_simp [hA0.ne', hτ.ne']
  simpa only [hratio] using
    hF.lintegral_sq_coherenceError_le_cutoff_add_log_window
      hδ P hx hA hAmax ha hab hconstant

end IsReifenbergSubspaceFamily
end

/-!
# Local fine and coarse Dini integration on the same family

Restricting the existing constant-fallback estimate
bounds the actual local upper endpoint by its truncated fine part and the
same fixed logarithmic cost. Integrating uses only measurability of the
constant summand; neither finite mass nor integrability is assumed.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace IsReifenbergSubspaceFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- The local Dini integral splits at the halved fine endpoint. No ordering
between the cutoff and either upper endpoint is required. -/
theorem lintegral_sq_coherenceError_local_le_half_fine_add_log_window
    (hδ : (δ : ℝ) ≤ 1 / 4) (P : AffineSubspace ℝ E)
    {x : E} {R A τ : ℝ} (hx : x ∈ ball (0 : E) 1) (hR : R ≤ 1)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hτ : 0 < τ)
    (hconstant : ∀ y ∈ ball (0 : E) 1, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    (∫⁻ s in Icc (c x) (2 * R),
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
    (∫⁻ s in Icc (c x) (min (2 * R) (τ / (2 * A))),
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) +
      ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) := by
  by_cases hsplit : 2 * R ≤ τ / (2 * A)
  · rw [min_eq_left hsplit]
    exact le_add_of_nonneg_right zero_le
  · rw [min_eq_right (le_of_not_ge hsplit)]
    calc
      _ ≤ ∫⁻ s in Icc (c x) 2,
          Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) :=
        lintegral_mono_set (fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩)
      _ ≤ _ := hF.lintegral_sq_coherenceError_le_half_fine_add_log_window
        hδ P hx hA hAmax hτ hconstant

/-- Integrating the local fine/coarse split on any measurable subset of B1
retains the same measure and is valid even when one or both sides are infinite. -/
theorem setLIntegral_sq_coherenceError_local_le_half_fine_add_log_window
    [MeasurableSpace E] (μ : Measure E) {S : Set E}
    (hS : MeasurableSet S) (hSball : S ⊆ ball (0 : E) 1)
    (hδ : (δ : ℝ) ≤ 1 / 4) (P : AffineSubspace ℝ E)
    {R A τ : ℝ} (hR : R ≤ 1)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hτ : 0 < τ)
    (hconstant : ∀ y ∈ ball (0 : E) 1, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    (∫⁻ x in S, ∫⁻ s in Icc (c x) (2 * R),
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ) ≤
    (∫⁻ x in S, ∫⁻ s in Icc (c x) (min (2 * R) (τ / (2 * A))),
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ) +
      ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) * μ S := by
  calc
    _ ≤ ∫⁻ x in S,
        (∫⁻ s in Icc (c x) (min (2 * R) (τ / (2 * A))),
          Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) +
          ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) ∂μ := by
      apply setLIntegral_mono' hS
      intro x hx
      exact hF.lintegral_sq_coherenceError_local_le_half_fine_add_log_window
        hδ P (hSball hx) hR hA hAmax hτ hconstant
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]

end IsReifenbergSubspaceFamily
end
