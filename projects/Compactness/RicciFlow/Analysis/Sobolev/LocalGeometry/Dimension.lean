/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.Absorb

/-! # The fixed original dimension-safe Sobolev exponent -/
noncomputable section
namespace RicciFlow.Analysis.Sobolev

/-- Revision 48 uses effective dimension three when n=2, and n otherwise. -/
def localSobolevDimension (n : ℕ) : ℕ := if n = 2 then 3 else n

/-- The prescribed effective dimension is above two and at least n. -/
theorem localSobolevDimension_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 < localSobolevDimension n ∧ n ≤ localSobolevDimension n := by
  unfold localSobolevDimension
  split_ifs <;> omega

/-- The final constant depends only on the actual dimension. -/
def coarseLocalSobolevConstant (n : ℕ) : ℝ := localSobolevConstant n (localSobolevDimension n)

theorem coarseLocalSobolevConstant_pos (n : ℕ) : 0 < coarseLocalSobolevConstant n :=
  localSobolevConstant_pos n _

end RicciFlow.Analysis.Sobolev
