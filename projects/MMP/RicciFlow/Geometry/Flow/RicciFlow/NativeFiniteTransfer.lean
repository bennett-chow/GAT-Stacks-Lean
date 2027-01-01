/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityFloor

/-! # A common law comparison on finitely many pieces -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A mass and comparison estimate local to a set of anchors.
The comparison measure can depend on the anchor and radius but
is dominated by one fixed finite measure. -/
def nativeLocalTransfer {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (W : ℝ → X → ℝ) (S : Set X) : Prop :=
  ∃ (ν : Measure X) (b : ℝ) (h : ℝ → ℝ), IsFiniteMeasure ν ∧ 0 < b ∧
    Tendsto h (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ h r ∧
      ∀ a ∈ S, ∃ μ σ : Measure X, IsFiniteMeasure μ ∧ σ ≤ ν ∧
        b ≤ μ.real (Metric.ball a (r ^ 2)) ∧
        ∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D → (∀ t, |deriv ψ t| ≤ D) →
          |(∫ x, ψ (W r x) ∂μ) - ∫ x, ψ (W r x) ∂σ| ≤ D * h r

/-- The constants, local scales, error functions and dominating
measures are all allowed to depend on the index. -/
def nativeFiniteTransferContract : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (W : ℝ → X → ℝ) (n : ℕ) (S : Fin n → Set X),
    (∀ a, ∃ i, a ∈ S i) → (∀ i, nativeLocalTransfer W (S i)) → nativeLocalTransfer W univ

private theorem transfer_union {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {W : ℝ → X → ℝ} {S T : Set X} (hs : nativeLocalTransfer W S)
    (ht : nativeLocalTransfer W T) : nativeLocalTransfer W (S ∪ T) := by
  obtain ⟨ν, b, h, hν, hb, hh, hs⟩ := hs
  obtain ⟨ν', c, k, hν', hc, hk, ht⟩ := ht
  refine ⟨ν + ν', min b c, fun r => h r + k r, inferInstance, lt_min hb hc,
    by simpa using hh.add hk, ?_⟩
  filter_upwards [hs, ht] with r hr hr'
  refine ⟨add_nonneg hr.1 hr'.1, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨μ, σ, hf, hσ, hm, he⟩ := hr.2 x hx
    refine ⟨μ, σ, hf, hσ.trans (fun U => by
      rw [Measure.add_apply]; exact le_add_of_nonneg_right bot_le),
      (min_le_left _ _).trans hm, ?_⟩
    intro ψ D hψ hD hd
    exact (he ψ D hψ hD hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr'.1) hD)
  obtain ⟨μ, σ, hf, hσ, hm, he⟩ := hr'.2 x hx
  refine ⟨μ, σ, hf, hσ.trans (fun U => by
    rw [Measure.add_apply]; exact le_add_of_nonneg_left bot_le),
    (min_le_right _ _).trans hm, ?_⟩
  intro ψ D hψ hD hd
  exact (he ψ D hψ hD hd).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr.1) hD)

/-- Add the finite majorants and error functions, taking the
smaller mass bound at each step. Overlapping anchors may use
either local witness. -/
theorem native_finite_transfer : nativeFiniteTransferContract := by
  intro X _ _ W n S hcov hS
  have h (s : Finset (Fin n)) : nativeLocalTransfer W {x | ∃ i ∈ s, x ∈ S i} := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, 1, fun _ => 0, inferInstance, zero_lt_one, tendsto_const_nhds, ?_⟩
      filter_upwards with r
      simp
    | @insert i s _ ih =>
      have he : {x | ∃ j ∈ insert i s, x ∈ S j} = S i ∪ {x | ∃ j ∈ s, x ∈ S j} := by
        ext x
        simp [or_and_right, exists_or]
      rw [he]
      exact transfer_union (hS i) ih
  have hu : {x | ∃ i ∈ (Finset.univ : Finset (Fin n)), x ∈ S i} = univ := by
    ext x
    simp [hcov x]
  rw [← hu]
  exact h _

end DifferentialGeometry.PDE.RicciFlow
end
