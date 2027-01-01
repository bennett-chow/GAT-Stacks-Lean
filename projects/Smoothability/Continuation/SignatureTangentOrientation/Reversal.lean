import Continuation.SignatureTangentOrientation.Gluing

/-! The original integral tangent-oriented fundamental class and its exact orientation reversal. -/
noncomputable section
open CategoryTheory TopologicalSpace Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.Donaldson Smoothability
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open LocalHomologyTransition IntegralEuclideanModelSimplex
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [CompactSpace M]

/-- The integral fundamental class uniquely selected by the tangent chart signs. -/
def tangentOrientedIntegralClass (o : ManifoldOrientation I₄ M 4) : integralSingularHomology 4 M :=
  (existsUnique_integralTangentChartCalibration4 o).choose

theorem tangentOrientedIntegralClass_calibration (o : ManifoldOrientation I₄ M 4) :
    IntegralTangentChartCalibration4 o (tangentOrientedIntegralClass o) :=
  (existsUnique_integralTangentChartCalibration4 o).choose_spec.1

theorem tangentOrientedIntegralClass_isFundamental (o : ManifoldOrientation I₄ M 4) :
    IsFundamentalClass4 (tangentOrientedIntegralClass o) :=
  isFundamentalClass4_of_signedCharts o _ (tangentOrientedIntegralClass_calibration o)

omit [CompactSpace M] [T2Space M] in
private theorem generator_opposite (o : ManifoldOrientation I₄ M 4) (p x : M)
    (hx : x ∈ (chartAt E₄ p).source) :
    signedChartGenerator o.opposite p x hx = -signedChartGenerator o p x hx := by
  classical
  unfold signedChartGenerator
  rw [ManifoldOrientation.opposite_orientation, Orientation.map_neg]
  let a := o.inChart p x (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  let c := integralEuclideanModelSimplex 3
  change (if -a = b then c else -c) = -(if a = b then c else -c)
  by_cases h : a = b
  · have hn : -a ≠ b := h ▸ Ne.symm (Module.Ray.ne_neg_self a)
    rw [ite_eq_left h, ite_eq_right hn]
  · have hn : a = -b := (Orientation.ne_iff_eq_neg a b (by simp)).mp h
    have hneg : -a = b := (congrArg Neg.neg hn).trans (neg_neg b)
    rw [ite_eq_right h, ite_eq_left hneg, neg_neg]

/-- Reversing the actual tangent orientation reverses the selected original integral class. -/
theorem tangentOrientedIntegralClass_opposite (o : ManifoldOrientation I₄ M 4) :
    tangentOrientedIntegralClass o.opposite = -tangentOrientedIntegralClass o := by
  symm
  apply (existsUnique_integralTangentChartCalibration4 o.opposite).choose_spec.2
  intro p x hx
  change (normalizedLocalHomologyIso 4 (chartAt E₄ p) x hx).hom.hom
    (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) (-tangentOrientedIntegralClass o)) =
      signedChartGenerator o.opposite p x hx
  rw [map_neg, map_neg, generator_opposite]
  exact congrArg Neg.neg (tangentOrientedIntegralClass_calibration o p x hx)

/-- Any supplied fundamental class on the simply connected manifold is the original
tangent-oriented class up to the unique orientation ambiguity. -/
theorem fundamentalClass4_eq_tangentOriented_or_neg [SimplyConnectedSpace M]
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    u = tangentOrientedIntegralClass o ∨ u = -(tangentOrientedIntegralClass o) :=
  fundamentalClass4_eq_or_eq_neg _ _ (tangentOrientedIntegralClass_isFundamental o) hu

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
