/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRadical

/-! # Compact uniformity of the exceptional power estimate -/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- Convert local power identities with continuous coefficients
and chart weights into a single bound everywhere on the compact
carrier. The powers and weights may vary with the center. -/
def nativeDiscPowerBoundContract : Prop :=
  ∀ {Y ι : Type*} [TopologicalSpace Y] [CompactSpace Y] [Fintype ι]
    (R q : Y → ℝ), (∀ y, 0 ≤ R y ∧ R y ≤ 1) → (∀ y, 0 ≤ q y) →
    (∀ c : Y, ∃ (k : ℕ) (_ : 0 < k) (e : Y → ℂ) (z b : Y → ι → ℂ) (u w : Y → ℝ),
      (∀ j, ContinuousAt (fun y => b y j) c) ∧ ContinuousAt u c ∧ ContinuousAt w c ∧
      ∀ᶠ y in 𝓝 c, 0 ≤ u y ∧ R y = u y * ‖e y‖ ^ 2 ∧
        e y ^ k = ∑ j, b y j * z y j ∧ (∑ j, ‖z y j‖ ^ 2) = w y * q y) →
    ∃ (K : ℕ) (_ : 0 < K) (δ : ℝ), 0 < δ ∧ ∀ y, δ * R y ^ K ≤ q y

private lemma disc_power_at {ι : Type*} [Fintype ι] (k : ℕ)
    (u w R q : ℝ) (e : ℂ) (b z : ι → ℂ) (hu : 0 ≤ u)
    (hr : R = u * ‖e‖ ^ 2) (he : e ^ k = ∑ j, b j * z j)
    (hz : (∑ j, ‖z j‖ ^ 2) = w * q) :
    R ^ k ≤ u ^ k * (∑ j, ‖b j‖ ^ 2) * w * q := by
  have ht : ‖e ^ k‖ ≤ ∑ j, ‖b j‖ * ‖z j‖ := by
    rw [he]
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => b j * z j)
  have hs := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖b j‖) (fun j => ‖z j‖))
  rw [hz, norm_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul] at hs
  rw [hr, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (pow_nonneg hu _)

private lemma disc_power_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (R q : Y → ℝ) (hr : ∀ y, 0 ≤ R y ∧ R y ≤ 1) (hq : ∀ y, 0 ≤ q y)
    (h : ∀ c : Y, ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ y in 𝓝 c, R y ^ k ≤ C * q y) :
    ∃ (K : ℕ) (_ : 0 < K) (δ : ℝ), 0 < δ ∧ ∀ y, δ * R y ^ K ≤ q y := by
  classical
  choose k C hc hl using h
  let U := fun c => {y | R y ^ k c ≤ C c * q y}
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U fun c _ => hl c
  let B := 1 + ∑ c ∈ t, C c
  have hp : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun c _ => (hc c).le)
  refine ⟨t.sup k + 1, Nat.succ_pos _, B⁻¹, inv_pos.mpr hp, ?_⟩
  intro y
  obtain ⟨c, hc', hy⟩ := Set.mem_iUnion₂.mp (ht (mem_univ y))
  have hk := (Finset.le_sup (f := k) hc').trans (Nat.le_succ _)
  have hB : C c ≤ B :=
    (Finset.single_le_sum (f := C) (fun a _ => (hc a).le) hc').trans
      (le_add_of_nonneg_left zero_le_one)
  rw [inv_mul_le_iff₀ hp]
  exact (pow_le_pow_of_le_one (hr y).1 (hr y).2 hk).trans
    (le_trans hy (mul_le_mul_of_nonneg_right hB (hq y)))

/-- Bound the finite coefficient norm locally after choosing
the power. A finite subcover gives the uniform estimate without
dividing by the product, including on the exceptional set. -/
theorem native_disc_power_bound : nativeDiscPowerBoundContract := by
  intro Y ι _ _ _ R q hr hq h
  apply disc_power_compact R q hr hq
  intro c
  obtain ⟨k, _, e, z, b, u, w, hb, hu, hw, he⟩ := h c
  let B := fun y => u y ^ k * (∑ j, ‖b y j‖ ^ 2) * w y
  have hs : ContinuousAt (fun y => ∑ j, ‖b y j‖ ^ 2) c :=
    tendsto_finsetSum _ fun j _ => ((hb j).norm.pow 2).tendsto
  have hc : ContinuousAt B c := ((hu.pow k).mul hs).mul hw
  have hlt : B c < |B c| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨k, |B c| + 1, by positivity, ?_⟩
  filter_upwards [he, hc.eventually (gt_mem_nhds hlt)] with y hy hy'
  exact (disc_power_at k _ _ _ _ _ (b y) (z y) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hy') (hq y))

end DifferentialGeometry.PDE.RicciFlow
end
