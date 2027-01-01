/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPoleCharts

/-! # Superlevels of the logarithm on its positive locus -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology

/-- Work only on the positive set and retain compactness
in the original ambient carrier. -/
def nativeDiscLogLevelsContract : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (q : Y → ℝ) (κ : ℝ),
    Continuous q → 0 < κ →
    let l := fun y => κ * Real.log (q y)
    (∀ s : ℝ, IsCompact {y | 0 < q y ∧ s ≤ l y}) ∧
    ∀ y, q y = 0 → ∀ s : ℝ, ∀ᶠ z in 𝓝 y, 0 < q z → l z < s

/-- Each threshold for l corresponds to a strictly positive
threshold for q. No value of log at zero enters the result. -/
theorem native_disc_log_levels : nativeDiscLogLevelsContract := by
  intro Y _ _ q κ hc hk l
  constructor
  · intro s
    have he : {y | 0 < q y ∧ s ≤ l y} = {y | Real.exp (s / κ) ≤ q y} := by
      ext y
      constructor
      · rintro ⟨hy, h⟩
        exact (Real.le_log_iff_exp_le hy).mp ((div_le_iff₀' hk).mpr h)
      intro h
      have hy := (Real.exp_pos (s / κ)).trans_le h
      exact ⟨hy, (div_le_iff₀' hk).mp ((Real.le_log_iff_exp_le hy).mpr h)⟩
    rw [he]
    exact (isClosed_le continuous_const hc).isCompact
  intro y hy s
  have h : q y < Real.exp (s / κ) := hy.symm ▸ Real.exp_pos _
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with z hz
  intro hp
  exact (lt_div_iff₀' hk).mp ((Real.log_lt_iff_lt_exp hp).mpr hz)

end DifferentialGeometry.PDE.RicciFlow
end
