/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Metric spaces with rescaled distance

`ScaledMetric c X` is a copy of `X` on which every distance is multiplied by `c`. It is a
one-field structure rather than a type synonym, so its metric never competes with the metric
of `X`. For `c ≠ 0` it is a metric space with the same topology, uniformity, Cauchy sequences
and Borel sets as `X`, and the canonical map `X → ScaledMetric c X` is a dilation of ratio
`c`. This is the distance scaling of parabolic rescaling.
-/

open scoped NNReal ENNReal

noncomputable section

/-- The space `X` with every distance multiplied by `c`. -/
structure ScaledMetric (c : ℝ≥0) (X : Type*) where
  /-- Regard a point of `X` as a point of the rescaled space. -/
  mk ::
  /-- The underlying point of `X`. -/
  val : X

namespace ScaledMetric

variable {c : ℝ≥0} {X : Type*}

@[ext] theorem ext {x y : ScaledMetric c X} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

@[simp] theorem val_mk (x : X) : (mk x : ScaledMetric c X).val = x := rfl

@[simp] theorem mk_val (x : ScaledMetric c X) : mk x.val = x := rfl

/-- The canonical bijection between `X` and its rescaled copy. -/
def equiv (c : ℝ≥0) (X : Type*) : X ≃ ScaledMetric c X where
  toFun := mk
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equiv_apply (x : X) : equiv c X x = mk x := rfl

@[simp] theorem equiv_symm_apply (x : ScaledMetric c X) : (equiv c X).symm x = x.val := rfl

section PseudoMetric

variable [PseudoMetricSpace X]

instance instPseudoMetricSpace : PseudoMetricSpace (ScaledMetric c X) where
  dist x y := c * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) c.coe_nonneg
  edist x y := c * edist x.val y.val
  edist_dist x y := by
    rw [edist_dist, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Rescaled distance, in terms of the underlying points. -/
theorem dist_def (x y : ScaledMetric c X) : dist x y = c * dist x.val y.val := rfl

/-- Rescaled extended distance, in terms of the underlying points. -/
theorem edist_def (x y : ScaledMetric c X) : edist x y = c * edist x.val y.val := rfl

@[simp] theorem dist_mk (x y : X) :
    dist (mk x : ScaledMetric c X) (mk y) = c * dist x y := rfl

@[simp] theorem edist_mk (x y : X) :
    edist (mk x : ScaledMetric c X) (mk y) = c * edist x y := rfl

/-- The canonical map multiplies distances by `c`. -/
theorem lipschitzWith_mk : LipschitzWith c (mk : X → ScaledMetric c X) :=
  fun _ _ => le_rfl

theorem continuous_mk : Continuous (mk : X → ScaledMetric c X) := lipschitzWith_mk.continuous

/-- At scale one the canonical map is an isometry. -/
theorem isometry_mk_one : Isometry (mk : X → ScaledMetric 1 X) := fun x y => by simp

end PseudoMetric

section Metric

variable [NeZero c]

theorem coe_ne_zero : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NeZero.ne c)

instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) where
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_def, mul_eq_zero] at h
    exact ext (dist_eq_zero.mp (h.resolve_left (NNReal.coe_ne_zero.mpr (NeZero.ne c))))

variable [PseudoMetricSpace X]

/-- Forgetting the rescaling divides distances by `c`. -/
theorem lipschitzWith_val : LipschitzWith c⁻¹ (val : ScaledMetric c X → X) := by
  intro x y
  refine le_of_eq ?_
  rw [edist_def, ENNReal.coe_inv (NeZero.ne c), ← mul_assoc,
    ENNReal.inv_mul_cancel coe_ne_zero ENNReal.coe_ne_top, one_mul]

/-- The canonical bijection is a uniform equivalence. -/
def uniformEquiv (c : ℝ≥0) [NeZero c] (X : Type*) [PseudoMetricSpace X] :
    X ≃ᵤ ScaledMetric c X where
  toEquiv := equiv c X
  uniformContinuous_toFun := (lipschitzWith_mk (c := c) (X := X)).uniformContinuous
  uniformContinuous_invFun := (lipschitzWith_val (c := c) (X := X)).uniformContinuous

/-- The canonical bijection is a homeomorphism. -/
def homeomorph (c : ℝ≥0) [NeZero c] (X : Type*) [PseudoMetricSpace X] :
    X ≃ₜ ScaledMetric c X :=
  (uniformEquiv c X).toHomeomorph

@[simp] theorem homeomorph_apply (x : X) : homeomorph c X x = mk x := rfl

@[simp] theorem homeomorph_symm_apply (x : ScaledMetric c X) :
    (homeomorph c X).symm x = x.val := rfl

/-- The canonical bijection is a dilation equivalence of ratio `c`. -/
def dilationEquiv (c : ℝ≥0) [NeZero c] (X : Type*) [PseudoMetricSpace X] :
    X ≃ᵈ ScaledMetric c X where
  toEquiv := equiv c X
  edist_eq' := ⟨c, NeZero.ne c, fun _ _ => rfl⟩

@[simp] theorem dilationEquiv_apply (x : X) : dilationEquiv c X x = mk x := rfl

theorem continuous_val : Continuous (val : ScaledMetric c X → X) := lipschitzWith_val.continuous

instance instCompleteSpace [CompleteSpace X] : CompleteSpace (ScaledMetric c X) :=
  (uniformEquiv c X).completeSpace_iff.mp inferInstance

instance instSeparableSpace [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (ScaledMetric c X) :=
  (homeomorph c X).surjective.denseRange.separableSpace (homeomorph c X).continuous

end Metric

section Measurable

variable [PseudoMetricSpace X]

/-- The Borel structure of the rescaled metric. -/
instance instMeasurableSpace : MeasurableSpace (ScaledMetric c X) := borel _

instance instBorelSpace : BorelSpace (ScaledMetric c X) := ⟨rfl⟩

variable [NeZero c] [MeasurableSpace X] [BorelSpace X]

omit [NeZero c] in
theorem measurable_mk : Measurable (mk : X → ScaledMetric c X) := continuous_mk.measurable

theorem measurable_val : Measurable (val : ScaledMetric c X → X) := continuous_val.measurable

/-- The canonical bijection is a measurable equivalence of Borel spaces. -/
def measurableEquiv (c : ℝ≥0) [NeZero c] (X : Type*) [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : X ≃ᵐ ScaledMetric c X :=
  (homeomorph c X).toMeasurableEquiv

@[simp] theorem measurableEquiv_apply (x : X) : measurableEquiv c X x = mk x := rfl

@[simp] theorem measurableEquiv_symm_apply (x : ScaledMetric c X) :
    (measurableEquiv c X).symm x = x.val := rfl

end Measurable

section Iterate

variable {c₁ c₂ : ℝ≥0} [PseudoMetricSpace X]

/-- Rescaling twice multiplies distances by the product of the factors. -/
theorem dist_mk_mk (x y : X) :
    dist (mk (mk x : ScaledMetric c₁ X) : ScaledMetric c₂ (ScaledMetric c₁ X)) (mk (mk y)) =
      (c₂ * c₁ : ℝ≥0) * dist x y := by
  simp [mul_assoc]

/-- Rescaling twice is isometric to one rescaling by the product of the factors. -/
theorem isometry_mk_comp_val_val :
    Isometry (fun x : ScaledMetric c₂ (ScaledMetric c₁ X) =>
      (mk x.val.val : ScaledMetric (c₂ * c₁) X)) := by
  intro x y
  simp [edist_def, mul_assoc]

end Iterate

section Equivalences

variable [PseudoMetricSpace X]

/-- At scale one the canonical bijection is an isometric equivalence. -/
def isometryEquivOne (X : Type*) [PseudoMetricSpace X] : X ≃ᵢ ScaledMetric 1 X where
  toEquiv := equiv 1 X
  isometry_toFun := isometry_mk_one

@[simp] theorem isometryEquivOne_apply (x : X) : isometryEquivOne X x = mk x := rfl

/-- Rescaling twice is isometrically equivalent to one rescaling by the product of the
factors. -/
def isometryEquivMul (c₁ c₂ : ℝ≥0) (X : Type*) [PseudoMetricSpace X] :
    ScaledMetric c₂ (ScaledMetric c₁ X) ≃ᵢ ScaledMetric (c₂ * c₁) X where
  toFun x := mk x.val.val
  invFun x := mk (mk x.val)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_mk_comp_val_val

@[simp] theorem isometryEquivMul_apply {c₁ c₂ : ℝ≥0} (x : ScaledMetric c₂ (ScaledMetric c₁ X)) :
    isometryEquivMul c₁ c₂ X x = mk x.val.val := rfl

/-- An isometric equivalence induces one between the rescaled copies. -/
def congr {Y : Type*} [PseudoMetricSpace Y] (c : ℝ≥0) (e : X ≃ᵢ Y) :
    ScaledMetric c X ≃ᵢ ScaledMetric c Y where
  toFun x := mk (e x.val)
  invFun y := mk (e.symm y.val)
  left_inv x := by simp
  right_inv y := by simp
  isometry_toFun x y := by simp [edist_def, e.isometry.edist_eq]

@[simp] theorem congr_apply {Y : Type*} [PseudoMetricSpace Y] (c : ℝ≥0) (e : X ≃ᵢ Y)
    (x : ScaledMetric c X) : congr c e x = mk (e x.val) := rfl

end Equivalences

end ScaledMetric

end
