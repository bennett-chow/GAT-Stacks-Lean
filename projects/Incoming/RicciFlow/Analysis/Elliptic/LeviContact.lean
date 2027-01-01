/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskMaximum
import RicciFlow.Analysis.Elliptic.LogVolumeConcave

/-! # A log volume comparison from disk tests at one extremum -/

open Set Filter Matrix
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- Trace the operator logarithm to compare two volume coefficients. -/
theorem log_volume_mono (ha : A.PosDef) (hb : B.PosDef) (h : A ≤ B) :
    Real.log A.det.re ≤ Real.log B.det.re := by
  have tr : trace (CFC.log A) ≤ trace (CFC.log B) :=
    (tracePositiveLinearMap ι ℝ ℂ).monotone (CFC.log_le_log h ha.isStrictlyPositive)
  rw [ha.trace_log_volume, hb.trace_log_volume] at tr
  exact (Complex.le_def.mp tr).1

/-- Multiplying the form by a positive real adds one logarithm per direction. -/
theorem log_volume_smul (ha : A.PosDef) {c : ℝ} (hc : 0 < c) :
    Real.log (c • A).det.re = Fintype.card ι * Real.log c + Real.log A.det.re := by
  have hp : 0 < A.det.re := (Complex.lt_def.mp ha.det_pos).1
  rw [det_smul_of_tower, Complex.real_smul, Complex.re_ofReal_mul,
    Real.log_mul (pow_pos hc _).ne' hp.ne', Real.log_pow]

end Matrix.PosDef

namespace Complex

variable {X ι : Type*} [Fintype ι] {v : X → ℝ} {x : X} {A : Matrix ι ι ℂ}

/-- Every direction is realized by a disk through x. Only the germ of
the continuous scalar extension g enters the formula. -/
def HasLeviDisks (v : X → ℝ) (x : X) (A : Matrix ι ι ℂ) : Prop :=
  ∀ w : ι → ℂ, ∃ (γ : ℂ → X) (g : ℂ → ℝ), γ 0 = x ∧ Continuous g ∧
    g =ᶠ[𝓝 0] v ∘ γ ∧ star w ⬝ᵥ A *ᵥ w = (diskLevi g 0 : ℂ)

/-- No positivity away from the point of contact is needed. -/
theorem HasLeviDisks.nonpos (disk : HasLeviDisks v x A) (symm : A.IsHermitian)
    (hm : IsMaxOn v univ x) : A ≤ 0 := by
  rw [Matrix.le_iff, zero_sub]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg symm.neg
  intro w
  obtain ⟨γ, g, hγ, cg, eq, form⟩ := disk w
  have top : IsLocalMax g 0 := by
    filter_upwards [eq] with z hz
    change g z ≤ g 0
    rw [hz, eq.eq_of_nhds, Function.comp_apply, Function.comp_apply, hγ]
    exact hm (mem_univ _)
  rw [neg_mulVec, dotProduct_neg, form, neg_nonneg]
  exact Complex.le_def.mpr ⟨diskLevi_nonpos top cg, rfl⟩

end Complex

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G W P : Matrix ι ι ℂ}

/-- The sign selects an upper or a lower test. Discard the nonnegative
pole form before comparing determinants. -/
theorem log_volume_at_contact {X : Type*} {f : X → ℝ} {x : X} {σ d c : ℝ}
    (sign : σ = 1 ∨ σ = -1) (hd : 0 ≤ d) (hc : 0 < c)
    (hg : G.PosDef) (hw : W.PosDef) (hp : P.PosSemidef)
    (disk : Complex.HasLeviDisks f x (σ • (G - c • W) + d • P))
    (hm : IsMaxOn f univ x) :
    σ * (Real.log G.det.re - Real.log W.det.re) ≤ σ * (Fintype.card ι * Real.log c) := by
  have cw := hw.smul hc
  have h := disk.nonpos (((hg.1.sub cw.1).smul (show IsSelfAdjoint σ from star_trivial _)).add
    (hp.1.smul (show IsSelfAdjoint d from star_trivial _))) hm
  have ord : σ • (G - c • W) ≤ 0 :=
    (le_add_of_nonneg_right (smul_nonneg hd hp.nonneg)).trans h
  rcases sign with rfl | rfl
  · rw [one_smul, sub_nonpos] at ord
    have cmp := hg.log_volume_mono cw ord
    rw [hw.log_volume_smul hc] at cmp
    linarith
  · rw [neg_one_smul, neg_nonpos, sub_nonneg] at ord
    have cmp := cw.log_volume_mono hg ord
    rw [hw.log_volume_smul hc] at cmp
    linarith

end Matrix
