/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonEnergy

/-! # Absorb the mean-zero sup norm on a finite family of charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Choose the common bound before w. A slope estimate on each
inner ball is needed only for large candidate bounds X. -/
def nativeMeanAbsorptionContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {N : ℕ} (U V : Fin N → Set E) (p : Fin N → E → M),
    (∀ i, U i ⊆ V i) → ∀ (A D L : ℝ) (J : Fin N → ℝ), 1 ≤ A → 1 ≤ D → 1 ≤ L →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : M → ℝ, Continuous w →
      (∀ d : ℝ, 0 ≤ d → (∀ i, ∀ z ∈ U i, DifferentiableAt ℝ (w ∘ p i) z ∧
        ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ (w ∘ p i) z v‖ ≤ d) → ∀ y, ‖w y‖ ≤ A * d) →
      (∀ X : ℝ, D ≤ X → (∀ y, ‖w y‖ ≤ X) →
        ∀ i, nativeJetBound (V i) (L * X) 2 (w ∘ p i)) →
      (∀ X : ℝ, D ≤ X → (∀ y, ‖w y‖ ≤ X) → ∀ i, J i < X →
        nativeJetBound (V i) (L * X) 1 (w ∘ p i) →
        ∀ z ∈ U i, ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ (w ∘ p i) z v‖ ≤ 1 / 2 / A * X) →
      (∀ y, ‖w y‖ ≤ C) ∧ ∀ i, nativeJetBound (V i) C 2 (w ∘ p i)

/-- A supremum above all the thresholds would bound itself
by half its value. Use the resulting common threshold once more
in the second jet estimate. -/
theorem native_mean_absorption : nativeMeanAbsorptionContract := by
  intro E _ _ M _ _ _ N U V p hsub A D L J hA hD hL
  obtain ⟨C, hC, hJ⟩ := ((eventually_ge_atTop D).and
    (eventually_all.mpr fun i => eventually_ge_atTop (J i))).exists
  have hc := hD.trans hC
  have ha := zero_lt_one.trans_le hA
  refine ⟨L * C, one_le_mul_of_one_le_of_one_le hL hc, ?_⟩
  intro w hw hmean hj hslope
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hw.norm.continuousOn
  let X := ‖w y‖
  have hx (z) : ‖w z‖ ≤ X := hy (mem_univ z)
  have hb : X ≤ C := by
    by_contra! h
    have hpos : 0 < X := (zero_lt_one.trans_le hc).trans h
    have hl := hC.trans h.le
    have he : ∀ z, ‖w z‖ ≤ A * (1 / 2 / A * X) := by
      apply hmean _ (by positivity)
      intro i z hz
      have hj' := (hj X hl hx i).1
      exact ⟨(hj'.1.1 z (hsub i hz)).differentiableAt (by simp),
        hslope X hl hx i ((hJ i).trans_lt h) hj' z hz⟩
    have hbad : X ≤ X / 2 := (he y).trans_eq (by field_simp)
    linarith only [hbad, hpos]
  have hsup (z) := (hx z).trans hb
  exact ⟨fun z => (hsup z).trans (le_mul_of_one_le_left (zero_le_one.trans hc) hL),
    hj C hC hsup⟩

end DifferentialGeometry.PDE.RicciFlow
end
