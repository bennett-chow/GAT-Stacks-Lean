import IndexTheory.Index.SpinorChartCoefficients4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linter

/-! Finite coordinate contraction of the actual chiral Clifford matrices.
The differential convention has negative cross-chiral square. No ellipticity
or unique-continuation hypothesis is supplied or concluded in this algebra. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.Spin4.CliffordCoordinateAlgebra4
open scoped BigOperators
open BundleCliffordCompatibility4 ChartCoefficientAlgebra
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Covector components in the given real moving frame, with the original
Euclidean coordinate norm and no change of scalar field. -/
def dualFrame {n : ℕ} (W : Fin 4 → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] E4 :=
  ∑ r, (innerSL ℝ (W r)).smulRight (EuclideanSpace.single r 1)

theorem dualFrame_apply {n : ℕ} (W : Fin 4 → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    dualFrame W ξ = ∑ r, inner ℝ (W r) ξ • EuclideanSpace.single r 1 := by
  simp only [dualFrame, sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

private theorem principal_contraction {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (W : Fin 4 → EuclideanSpace ℝ (Fin n)) (L : Fin 4 → F →L[ℝ] G)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ξ j • principalCoefficient W L j) = ∑ r, inner ℝ (W r) ξ • L r := by
  simp only [principalCoefficient, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_smul]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem positive_contraction {n : ℕ} (W : Fin 4 → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ξ j • principalCoefficient W
      (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j) =
      positiveCliffordAction (dualFrame W ξ) := by
  rw [principal_contraction, dualFrame_apply, map_sum]
  simp only [map_smul]
  rfl

theorem negative_contraction {n : ℕ} (W : Fin 4 → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ξ j • principalCoefficient W
      (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j) =
      negativeCliffordAction (dualFrame W ξ) := by
  rw [principal_contraction, dualFrame_apply, map_sum]
  simp only [map_smul]
  rfl

theorem negative_positive_square (v : E4) (s : positiveSpinors) :
    negativeCliffordAction v (positiveCliffordAction v s) = (-‖v‖ ^ 2 : ℝ) • s := by
  apply Subtype.ext
  change fiberSymbol v (fiberSymbol v (s : SpinorFiber)) = _
  rw [fiberSymbol_sq]
  rfl

theorem positive_negative_square (v : E4) (s : negativeSpinors) :
    positiveCliffordAction v (negativeCliffordAction v s) = (-‖v‖ ^ 2 : ℝ) • s := by
  apply Subtype.ext
  change fiberSymbol v (fiberSymbol v (s : SpinorFiber)) = _
  rw [fiberSymbol_sq]
  rfl

theorem norm_positive_square (v : E4) (s : positiveSpinors) :
    ‖positiveCliffordAction v s‖ ^ 2 = ‖v‖ ^ 2 * ‖s‖ ^ 2 := by
  change ‖fiberSymbol v (s : SpinorFiber)‖ ^ 2 = _
  exact norm_fiberSymbol_sq v s

theorem norm_negative_square (v : E4) (s : negativeSpinors) :
    ‖negativeCliffordAction v s‖ ^ 2 = ‖v‖ ^ 2 * ‖s‖ ^ 2 := by
  change ‖fiberSymbol v (s : SpinorFiber)‖ ^ 2 = _
  exact norm_fiberSymbol_sq v s

section ActualCharts
open ChartCoefficients4 DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)

/-- Actual coordinate covector expressed in the original pushed orthonormal frame. -/
def coordinateCovector (a b : M) (y : EuStd) : EuStd →L[ℝ] E4 :=
  dualFrame (fun r => pushedFrameDirection (C := C) g q a b r y)

theorem actual_positive_contraction (a b : M) (y ξ : EuStd) :
    (∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j y) =
      positiveCliffordAction (coordinateCovector (C := C) g q a b y ξ) :=
  positive_contraction _ ξ

theorem actual_negative_contraction (a b : M) (y ξ : EuStd) :
    (∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j y) =
      negativeCliffordAction (coordinateCovector (C := C) g q a b y ξ) :=
  negative_contraction _ ξ

/-- The genuine coordinate principal symbols have the negative cross-chiral
Riemannian square, with the actual variable frame transport. -/
theorem actual_negative_positive_square (a b : M) (y ξ : EuStd) (s : positiveSpinors) :
    (∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j y)
      ((∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j y) s) =
      (-‖coordinateCovector (C := C) g q a b y ξ‖ ^ 2 : ℝ) • s := by
  rw [actual_negative_contraction,actual_positive_contraction]
  exact negative_positive_square _ s

theorem actual_positive_negative_square (a b : M) (y ξ : EuStd) (s : negativeSpinors) :
    (∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j y)
      ((∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j y) s) =
      (-‖coordinateCovector (C := C) g q a b y ξ‖ ^ 2 : ℝ) • s := by
  rw [actual_positive_contraction,actual_negative_contraction]
  exact positive_negative_square _ s

theorem actual_positive_norm_square (a b : M) (y ξ : EuStd) (s : positiveSpinors) :
    ‖(∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j y) s‖ ^ 2 =
      ‖coordinateCovector (C := C) g q a b y ξ‖ ^ 2 * ‖s‖ ^ 2 := by
  rw [actual_positive_contraction]
  exact norm_positive_square _ s

theorem actual_negative_norm_square (a b : M) (y ξ : EuStd) (s : negativeSpinors) :
    ‖(∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j y) s‖ ^ 2 =
      ‖coordinateCovector (C := C) g q a b y ξ‖ ^ 2 * ‖s‖ ^ 2 := by
  rw [actual_negative_contraction]
  exact norm_negative_square _ s
end ActualCharts
end IndexTheory.Index.Spin4.CliffordCoordinateAlgebra4
