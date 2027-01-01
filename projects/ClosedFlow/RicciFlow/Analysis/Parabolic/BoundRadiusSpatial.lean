/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.BoundRadius
import Mathlib.Tactic.Ring
/-! # Spatial comparison for the extended parabolic bound radius -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
namespace DifferentialGeometry.Analysis.Parabolic
variable {X : Type*} {d : ℝ → X → X → ℝ≥0∞} {F : ℝ → X → ℝ} {I : Set ℝ}

/-- The extended parabolic bound radius loses at most the spatial distance. -/
theorem parabolicBoundRadius_le_add_dist
    (htri : ∀ t (x y z : X), d t x z ≤ d t x y + d t y z) (x y : X) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F I y t + d t x y := by
  unfold parabolicBoundRadius
  refine iSup_le fun r => iSup_le fun hr => ?_
  change ENNReal.ofReal r ≤ parabolicBoundRadius d F I y t + d t x y
  by_cases hd : ENNReal.ofReal r ≤ d t x y
  · exact hd.trans (le_add_left le_rfl)
  · have hdist : d t x y < ENNReal.ofReal r := lt_of_not_ge hd
    have hfin : d t x y ≠ ⊤ := ne_top_of_lt hdist
    let ε := (d t x y).toReal
    have he : 0 ≤ ε := ENNReal.toReal_nonneg
    have her : ε < r := by
      have h := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hdist
      simpa only [ENNReal.toReal_ofReal hr.1.le] using h
    let ρ := r - ε
    have hρ : 0 < ρ := sub_pos.mpr her
    have hρr : ρ ≤ r := sub_le_self _ he
    have hnew : IsParabolicBoundRadius d F I y t ρ := by
      refine ⟨hρ, ?_⟩
      intro s hs hst z hz
      have hball : d t x z < ENNReal.ofReal r := by
        have hb := (htri t x y z).trans_lt (ENNReal.add_lt_add_left hfin hz)
        have hsum : d t x y + ENNReal.ofReal ρ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add he hρ.le]
          congr 1
          dsimp only [ρ, ε]
          ring
        rwa [hsum] at hb
      have hsq : ρ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hρ.le hr.1.le).mpr hρr
      exact (hr.2 s hs (hst.trans hsq) z hball).trans
        ((sq_le_sq₀ (inv_nonneg.mpr hr.1.le) (inv_nonneg.mpr hρ.le)).mpr
          (inv_anti₀ hρ hρr))
    calc
      ENNReal.ofReal r = ENNReal.ofReal ρ + d t x y := by
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add hρ.le he]
        congr 1
        dsimp only [ρ, ε]
        ring
      _ ≤ parabolicBoundRadius d F I y t + d t x y := add_le_add hnew.le_radius le_rfl
end DifferentialGeometry.Analysis.Parabolic
