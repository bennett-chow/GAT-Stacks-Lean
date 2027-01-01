/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Projection and the literal zero section of actual L² product slices -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- The actual factor projection in the supplied product isometry. -/
def closedLineFactorProjection (t : I) (y : P.Slice t) : X t := ((e t).symm y).ofLp.1
/-- The distinguished factor inclusion uses real coordinate exactly zero. -/
def closedLineFactorZero (t : I) (x : X t) : P.Slice t := e t (WithLp.toLp 2 (x,0))
/-- The complementary real coordinate. -/
def closedLineFactorReal (t : I) (y : P.Slice t) : ℝ := ((e t).symm y).ofLp.2

@[simp] theorem closedLineFactorProjection_zero (t : I) (x : X t) :
    closedLineFactorProjection P X e t (closedLineFactorZero P X e t x) = x := by
  simp [closedLineFactorProjection,closedLineFactorZero]

theorem closedLineFactorProjection_lipschitz (t : I) :
    LipschitzWith 1 (closedLineFactorProjection P X e t) := by
  intro x y
  simp only [ENNReal.coe_one,one_mul]
  exact (WithLp.edist_fst_le ((e t).symm x) ((e t).symm y)).trans_eq
    ((e t).symm.isometry.edist_eq x y)

theorem closedLineFactorZero_isometry (t : I) : Isometry (closedLineFactorZero P X e t) := by
  intro x y
  rw [closedLineFactorZero,closedLineFactorZero,(e t).isometry.edist_eq,
    WithLp.prod_edist_eq_add (p := 2) (by norm_num)]
  change ((edist x y)^((2:ℝ≥0∞).toReal)+
    (edist (0:ℝ) 0)^((2:ℝ≥0∞).toReal))^(1/(2:ℝ≥0∞).toReal) = edist x y
  simp only [edist_self,ENNReal.toReal_ofNat]
  rw [ENNReal.zero_rpow_of_pos (by norm_num),add_zero,← ENNReal.rpow_mul]
  norm_num

theorem closedLineFactorReal_continuous (t : I) : Continuous (closedLineFactorReal P X e t) := by
  apply LipschitzWith.continuous (K := 1)
  intro x y
  simp only [ENNReal.coe_one,one_mul]
  exact (WithLp.edist_snd_le ((e t).symm x) ((e t).symm y)).trans_eq
    ((e t).symm.isometry.edist_eq x y)

include e in
/-- Completeness of the factor is derived from the closed zero-coordinate
slice of the actual complete source slice. -/
theorem closedLineFactor_complete (t : I) : CompleteSpace (X t) := by
  have hrange : range (closedLineFactorZero P X e t) =
      {y | closedLineFactorReal P X e t y = 0} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      simp [closedLineFactorReal,closedLineFactorZero]
    · intro hy
      refine ⟨closedLineFactorProjection P X e t y,?_⟩
      apply (e t).symm.injective
      simp only [closedLineFactorZero,IsometryEquiv.symm_apply_apply]
      apply WithLp.ofLp_injective
      exact Prod.ext rfl hy.symm
  have hclosed : IsClosed (range (closedLineFactorZero P X e t)) := by
    rw [hrange]
    exact isClosed_eq (closedLineFactorReal_continuous P X e t) continuous_const
  exact (closedLineFactorZero_isometry P X e t).isUniformInducing.completeSpace hclosed.isComplete

include e in
/-- Separability is inherited from the actual complete separable source
slice through the isometric zero section. -/
theorem closedLineFactor_separable (t : I) : SeparableSpace (X t) :=
  (closedLineFactorZero_isometry P X e t).isEmbedding.separableSpace

end RicciFlow.VolumeDichotomy
