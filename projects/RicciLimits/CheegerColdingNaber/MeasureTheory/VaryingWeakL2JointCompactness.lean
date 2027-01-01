/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2JointNorm
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2SharpFamily

/-! Simultaneous scalar weak compactness with sharp joint L2 energy. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory

/-- An eventual joint energy bound gives one weak subsequence for a finite
family and the exact joint bound on its canonical limits. -/
theorem exists_weak_l2_family_subsequence_of_joint_energy
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    {ι : Type*} [Fintype ι]
    (f : ∀ i, ι → Lp ℝ 2 (μ i : Measure (X i)))
    {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∑ α, ‖f i α‖ ^ 2 ≤ A + ε) :
    ∃ (σ : ℕ → ℕ) (w : ι → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∑ α, ‖w α‖ ^ 2 ≤ A) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, f (σ i) α x * T (e (σ i) x)
        ∂(μ (σ i) : Measure (X (σ i)))) atTop
        (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  classical
  have hf (α : ι) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ‖f i α‖ ≤ Real.sqrt A + ε := by
    have hgap : 0 < (Real.sqrt A + ε) ^ 2 - A := by
      nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A]
    filter_upwards [hbound _ hgap] with i hi
    have hs : ‖f i α‖ ^ 2 ≤ ∑ β, ‖f i β‖ ^ 2 :=
      Finset.single_le_sum (fun β _ => sq_nonneg ‖f i β‖) (Finset.mem_univ α)
    nlinarith [Real.sqrt_nonneg A, norm_nonneg (f i α)]
  obtain ⟨σ, w, hσ, _, ht⟩ :=
    exists_weak_l2_family_subsequence_of_eventual_norm_bounds μ e hμ f
      (fun _ => Real.sqrt_nonneg A) hf
  refine ⟨σ, w, hσ, ?_, ht⟩
  apply sum_norm_sq_le_of_varying_l2_family_tests
    (fun i => μ (σ i)) (fun i => e (σ i)) (hμ.comp hσ.tendsto_atTop)
    (fun i => f (σ i)) w ht hA
  intro ε hε
  exact hσ.tendsto_atTop.eventually (hbound ε hε)
end MeasureTheory
