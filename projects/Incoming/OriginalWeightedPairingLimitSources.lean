/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedPairingLimit
import OriginalBianchiTestSources

/-! # The pairing error on almost every physical slice -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A single action sequence works for every positive error coefficient.
There is no joint measurability assumption on the auxiliary compact tests. -/
def nativeWeightedPairingDefectContract (ν : Measure Y) (m : Y → Measure X) : Prop :=
  ∀ (B A D H : ℝ) (C : Y → X → ℝ) (E : ℕ → Y → X → ℝ) (e : Y → X → ℝ)
      (F : ℕ → Y → X → ℝ) (f : Y → X → ℝ) (K : ℕ → Y → X → ℝ) (k : Y → X → ℝ),
    0 ≤ B → nativeActionBound ν m C D → (∀ j, nativeActionBound ν m (E j) A) →
    nativeActionBound ν m e H →
    (∀ᵐ t ∂ν, nativeWeightedSlice (m t) B (C t) (fun j => E j t) (e t)
      (fun j => F j t) (f t) (fun j => K j t) (k t)) →
    let q := fun t => ∫ x, k t x * f t x ∂m t
    let Q := fun j t => ∫ x, K j t x * F j t x ∂m t
    nativePairingDefect ν (fun j t => Q j t - q t) ∧
      (AEStronglyMeasurable q ν → Integrable q ν)

/-- Keep the two energy majorants fixed, while the integrable upper
bound for the remainder may depend on the Young coefficient. -/
theorem native_weighted_pairing_defect (ν : Measure Y) (m : Y → Measure X) :
    nativeWeightedPairingDefectContract ν m := by
  intro B A D H C E e F f K k hB hC hE he hs q Q
  obtain ⟨c, ic, _, hc⟩ := hC
  obtain ⟨r, ir, hr, he'⟩ := he
  choose w iw hw hE' using hE
  have h : ∀ᵐ t ∂ν, |q t| ≤ r t + B ^ 2 * c t ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ j, |Q j t - q t| ≤ δ * (w j t + r t) + 2 * B ^ 2 * c t / δ) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |Q j t - q t| ≤ δ * (w j t + r t) + ε := by
    filter_upwards [hc, he', ae_all_iff.mpr hE', hs] with t h₁ h₂ h₃ ht
    obtain ⟨_, hb, _, hd⟩ := native_weighted_pairing_limit (m t) B (C t) (fun j => E j t)
      (e t) (fun j => F j t) (f t) (fun j => K j t) (k t) hB h₁.1 h₁.2.1
      (fun j => ⟨(h₃ j).1, (h₃ j).2.1⟩) h₂.1 h₂.2.1 ht
    refine ⟨hb.trans (add_le_add h₂.2.2 (mul_le_mul_of_nonneg_left h₁.2.2 (sq_nonneg B))), ?_⟩
    intro δ hδ
    have hle (j) := mul_le_mul_of_nonneg_left
      (add_le_add (h₃ j).2.2 h₂.2.2) hδ.le
    obtain ⟨hg, hl⟩ := hd δ hδ
    refine ⟨fun j => (hg j).trans (add_le_add (hle j)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁.2.2 (by positivity)) hδ.le)), ?_⟩
    intro ε hε
    filter_upwards [hl ε hε] with j hj using hj.trans (add_le_add_left (hle j) ε)
  constructor
  · refine ⟨fun j t => w j t + r t, A + H, ?_, ?_⟩
    · intro j
      refine ⟨(iw j).add ir, ?_, ?_⟩
      · filter_upwards [hE' j, he'] with t hj ht
        exact add_nonneg ((integral_nonneg_of_ae hj.2.1).trans hj.2.2)
          ((integral_nonneg_of_ae ht.2.1).trans ht.2.2)
      rw [integral_add (iw j) ir]
      exact add_le_add (hw j) hr
    intro δ hδ
    exact ⟨⟨_, (ic.const_mul (2 * B ^ 2)).div_const δ,
      fun j => h.mono fun _ ht => (ht.2 δ hδ).1 j⟩, h.mono fun _ ht => (ht.2 δ hδ).2⟩
  intro hm
  refine (ir.add (ic.const_mul (B ^ 2))).mono' hm ?_
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs]
  exact ht.1

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_weighted_pairing_defect))

end DifferentialGeometry.PDE.RicciFlow
end
