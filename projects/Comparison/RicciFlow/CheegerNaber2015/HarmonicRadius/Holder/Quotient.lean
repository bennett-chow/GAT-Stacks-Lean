/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.FirstJetRescale
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity

/-! # Near-maximizers of the global Hölder quotient of a compactly supported first jet -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem holderWith_iff_dist_bound {f : E → F} {C α : ℝ≥0} :
    HolderWith C α f ↔ ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ) := by
  refine ⟨fun H => H.dist_le, fun H x y => ?_⟩
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  exact H x y

def holderQuotient (f : E → F) (α : ℝ≥0) (x y : E) : ℝ :=
  dist (f x) (f y) / dist x y ^ (α : ℝ)

def holderSeminorm (f : E → F) (α : ℝ≥0) : ℝ :=
  sSup (range fun p : E × E => holderQuotient f α p.1 p.2)

theorem holderQuotient_le {f : E → F} {C α : ℝ≥0} (H : HolderWith C α f) (x y : E) :
    holderQuotient f α x y ≤ C := by
  by_cases hxy : x = y
  · simp [holderQuotient, hxy]
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)).2 (H.dist_le x y)

theorem holderQuotient_le_seminorm {f : E → F} {C α : ℝ≥0} (H : HolderWith C α f) (x y : E) :
    holderQuotient f α x y ≤ holderSeminorm f α :=
  le_csSup ⟨(C : ℝ), fun _ ⟨p, hp⟩ => hp ▸ holderQuotient_le H p.1 p.2⟩
    (mem_range_self (x, y))

theorem holderSeminorm_nonneg {f : E → F} {C α : ℝ≥0} (H : HolderWith C α f) :
    0 ≤ holderSeminorm f α :=
  (div_nonneg dist_nonneg (Real.rpow_nonneg dist_nonneg _)).trans (holderQuotient_le_seminorm H 0 0)

theorem dist_le_holderSeminorm_mul {f : E → F} {C α : ℝ≥0} (H : HolderWith C α f) (x y : E) :
    dist (f x) (f y) ≤ holderSeminorm f α * dist x y ^ (α : ℝ) := by
  by_cases hxy : x = y
  · simpa only [hxy, dist_self] using mul_nonneg (holderSeminorm_nonneg H)
      (Real.rpow_nonneg (le_refl 0) (α : ℝ))
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)).mp
      (holderQuotient_le_seminorm H x y)

/-- A positive seminorm admits a pair attaining half of it, with the first
point in the support. The support need not have any boundary regularity. -/
theorem exists_half_holderQuotient {f : E → F} {α : ℝ≥0} (hM : 0 < holderSeminorm f α) :
    ∃ x ∈ tsupport f, ∃ y, x ≠ y ∧ holderSeminorm f α / 2 < holderQuotient f α x y := by
  obtain ⟨_, ⟨⟨x, y⟩, rfl⟩, hh⟩ :=
    exists_lt_of_lt_csSup (range_nonempty (fun p : E × E => holderQuotient f α p.1 p.2))
      (show holderSeminorm f α / 2 < holderSeminorm f α from half_lt_self hM)
  have hp : 0 < holderQuotient f α x y := (half_pos hM).trans hh
  have hne : f x ≠ f y := by
    intro heq
    simp [holderQuotient, heq] at hp
  have hxy : x ≠ y := fun hxy => hne (congrArg f hxy)
  by_cases hx : f x = 0
  · refine ⟨y, subset_tsupport f (fun hy => hne (hx.trans hy.symm)), x, hxy.symm, ?_⟩
    simpa only [holderQuotient, dist_comm (f y) (f x), dist_comm y x] using hh
  · exact ⟨x, subset_tsupport f hx, y, hxy, hh⟩

variable [NormedSpace ℝ E]

theorem exists_holder_fderiv_of_smooth_compact {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C, HolderWith C α (fderiv ℝ u) := by
  obtain ⟨_, C, _, hC⟩ :=
    Analysis.Schauder.exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
      (hu.fderiv_right (m := 1) (by simp)) (hc.fderiv ℝ) hα
  exact ⟨C, hC⟩

end DifferentialGeometry.HarmonicRadius
