/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FiniteCoreEntropy

/-! # Heat-moment and reference-partition estimates for a rounded comparison potential -/
noncomputable section
open Set Function MeasureTheory Real
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- If constants approximate a comparison potential from below on disjoint measured
cores, their discrete heat moment lies below the actual moment on the window. -/
theorem core_sum_le_window_moment (μ : Measure X) (I : Finset ℕ) (K : ℕ → Set X)
    {W : Set X} (hW : MeasurableSet W) (h : X → ℝ) (hi : IntegrableOn h W μ)
    (hpos : ∀ x ∈ W, 0 ≤ h x) (w : ℕ → ℝ)
    (hm : ∀ i ∈ I, MeasurableSet (K i)) (hd : (I : Set ℕ).PairwiseDisjoint K)
    (hsub : ∀ i ∈ I, K i ⊆ W) (hfin : ∀ i ∈ I, μ (K i) ≠ ⊤)
    (hw : ∀ i ∈ I, ∀ x ∈ K i, w i ≤ h x) :
    ∑ i ∈ I, μ.real (K i) * w i ≤ ∫ x in W, h x ∂μ := by
  have hU : (⋃ i ∈ I, K i) ⊆ W := iUnion₂_subset hsub
  calc
    _ ≤ ∑ i ∈ I, ∫ x in K i, h x ∂μ := by
      apply Finset.sum_le_sum
      intro i hi'
      rw [← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hfin i hi')) (hi.mono_set (hsub i hi'))
        (hm i hi') (hw i hi')
    _ = ∫ x in ⋃ i ∈ I, K i, h x ∂μ := (integral_biUnion_finset I hm hd
      (fun i hi' => hi.mono_set (hsub i hi'))).symm
    _ ≤ _ := setIntegral_mono_set hi ((ae_restrict_mem hW).mono fun x hx => hpos x hx)
      hU.eventuallyLE

/-- On the same cores the exponential test costs at most a factor exp δ. -/
theorem core_sum_le_window_partition (μ : Measure X) (I : Finset ℕ) (K : ℕ → Set X)
    {W : Set X} (hW : MeasurableSet W) (h : X → ℝ)
    (hi : IntegrableOn (fun x => exp (-h x)) W μ) (w : ℕ → ℝ) (δ : ℝ)
    (hm : ∀ i ∈ I, MeasurableSet (K i)) (hd : (I : Set ℕ).PairwiseDisjoint K)
    (hsub : ∀ i ∈ I, K i ⊆ W) (hfin : ∀ i ∈ I, μ (K i) ≠ ⊤)
    (hw : ∀ i ∈ I, ∀ x ∈ K i, h x ≤ w i + δ) :
    ∑ i ∈ I, μ.real (K i) * exp (-w i) ≤ exp δ * ∫ x in W, exp (-h x) ∂μ := by
  rw [← integral_const_mul]
  apply core_sum_le_window_moment μ I K hW _ (hi.const_mul _) (fun _ _ => by positivity)
    (fun i => exp (-w i)) hm hd hsub hfin
  intro i hi x hx
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [hw i hi x hx])

end MeasureTheory
