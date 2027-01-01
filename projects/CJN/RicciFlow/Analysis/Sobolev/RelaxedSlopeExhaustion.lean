/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyExhaustion

/-!
# Local-to-global identification of actual relaxed slopes

A global L2 pair belongs to the actual relaxed-slope relation precisely when
its restrictions do so on a directed open cover. Exact energy exhaustion gives
global finite energy, and exact slope restriction plus a countable subcover
recovers the pointwise bound. Expanding balls give the standard special case.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem isRelaxedSlope_iff_open_cover {ι : Type*}
    {μ : Measure X} (u G : Lp ℝ 2 μ) (S : ι → Set X) (hS : ∀ i, IsOpen (S i))
    (hcover : ⋃ i, S i = univ) (hdir : Directed (· ⊆ ·) S) :
    IsRelaxedSlope μ u G ↔ ∀ i,
      IsRelaxedSlope (μ.restrict (S i)) (Lp.restrictL2 μ (S i) u)
        (Lp.restrictL2 μ (S i) G) := by
  classical
  constructor
  · exact fun h i => h.restrict (S i)
  intro h
  have hcov : (univ : Set X) ⊆ ⋃ i, S i := by rw [hcover]
  have : Nonempty ι := by
    let x : X := Classical.choice inferInstance
    obtain ⟨i, _⟩ := mem_iUnion.mp (hcov (mem_univ x))
    exact ⟨i⟩
  have hu : cheegerEnergy μ u ≠ ∞ := by
    rw [cheegerEnergy_eq_iSup_open_cover u S hS hcover hdir]
    apply ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2))
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    apply iSup_le
    intro i
    apply (h i).cheegerEnergy_le.trans
    apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    exact ((Lp.restrictL2 μ (S i)).le_opNorm G).trans
      ((mul_le_mul_of_nonneg_right (Lp.norm_restrictL2_le μ (S i)) (norm_nonneg G)).trans_eq
        (one_mul _))
  have hlocal (i : ι) : ∀ᵐ x ∂μ, x ∈ S i → minimalRelaxedSlope u hu x ≤ G x := by
    apply (ae_restrict_iff' (hS i).measurableSet).mp
    have hmin := minimalRelaxedSlope_le _ (cheegerEnergy_restrict_ne_top u hu (S i)) (h i)
    rw [minimalRelaxedSlope_open_restrict u hu (hS i)] at hmin
    filter_upwards [(Lp.coeFn_le _ _).mpr hmin,
      Lp.coeFn_restrictL2 μ (S i) (minimalRelaxedSlope u hu),
      Lp.coeFn_restrictL2 μ (S i) G] with x hx hy hz
    rwa [hy, hz] at hx
  obtain ⟨c, hc, hccov⟩ :=
    (HereditarilyLindelofSpace.isLindelof (univ : Set X)).elim_countable_subcover S hS hcov
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ c, x ∈ S i → minimalRelaxedSlope u hu x ≤ G x :=
    (ae_ball_iff hc).mpr fun i _ => hlocal i
  apply (minimalRelaxedSlope_spec u hu).1.mono
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hall] with x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hccov (mem_univ x))
  exact hx i hi hxi

theorem isRelaxedSlope_iff_ball_restrict (o : X) {μ : Measure X} (u G : Lp ℝ 2 μ) :
    IsRelaxedSlope μ u G ↔ ∀ n : ℕ,
      IsRelaxedSlope (μ.restrict (ball o (n : ℝ)))
        (Lp.restrictL2 μ (ball o (n : ℝ)) u) (Lp.restrictL2 μ (ball o (n : ℝ)) G) := by
  apply isRelaxedSlope_iff_open_cover u G (fun n : ℕ => ball o (n : ℝ))
    (fun _ => isOpen_ball)
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x o)
    exact ⟨n, hn⟩
  · intro i j
    refine ⟨max i j, ball_subset_ball ?_, ball_subset_ball ?_⟩
    · exact_mod_cast le_max_left i j
    · exact_mod_cast le_max_right i j
end MeasureTheory
