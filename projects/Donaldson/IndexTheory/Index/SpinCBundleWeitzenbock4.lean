import IndexTheory.Index.SpinCBundleSquareTransport4
import IndexTheory.Index.SpinCDeterminantCurvature4

/-!
# The actual global chiral squares in every compatible chart

The Dirac compositions and negative metric traces are the original bundle
operators. The curvature term is evaluated from the actual constructed
connection on the same determinant line. Scalar and half-curvature coefficients
are derived from the moving-frame formula. Intrinsic tensor descent of the
curvature action is separate from these every-chart identities.
-/

namespace IndexTheory.Index.Spin4.BundleWeitzenbock4.Helpers
noncomputable section
open DifferentialGeometry Filter Set
open BundleSquareTransport4 DeterminantConnection4 DeterminantCurvature4
open TwoFormRepresentation4
open scoped Manifold ContDiff Topology

section Comparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The actual determinant connection coefficient equals the explicit
one-form pullback at every point lying in the same determinant chart. -/
theorem determinantChartForm_inverseChart_eq (i : ι) (a : M) {z : E}
    (hzBase : (extChartAt I a).symm z ∈ C.baseSet i) :
    determinantChartForm C i (extChartAt I a).symm z =
      inverseChartPullback (determinantForm C i) a z := by
  ext X
  rw [determinantChartForm_apply C i (extChartAt I a).symm hzBase]
  rfl

variable [I.Boundaryless]

/-- The equality of the actual coefficient and explicit pullback holds on
the open original chart domain, so it can be used under ordinary derivatives. -/
theorem inverseChartPullback_determinantForm_eventuallyEq (i : ι) (a : M) {z : E}
    (hzDomain : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    inverseChartPullback (determinantForm C i) a =ᶠ[𝓝 z]
      determinantChartForm C i (extChartAt I a).symm := by
  filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hzDomain]
    with w hw
  exact (determinantChartForm_inverseChart_eq C i a hw.2).symm

/-- Full coefficient smoothness is inherited from the actual constructed
determinant connection through the proved neighborhood equality. -/
theorem contDiffAt_inverseChartPullback_determinantForm (i : ι) (a : M) {z : E}
    (hzDomain : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ContDiffAt ℝ ∞ (inverseChartPullback (determinantForm C i) a) z := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hzDomain.1)
  exact (contDiffAt_determinantChartForm C i hf hzDomain.2).congr_of_eventuallyEq
    (inverseChartPullback_determinantForm_eventuallyEq C i a hzDomain)

end Comparison

section FourDimensions
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The six explicit determinant-curvature coordinates are evaluations of
the actual constructed determinant connection curvature on the same directions. -/
theorem determinantCurvatureCoordinates_inverseChartPullback
    (g : SmoothRiemannianMetric I M) (q : ∀ y : M, MetricTangentCoframe g y)
    (i : ι) (a : M) {z : E4}
    (hzDomain : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) (p : Fin 6) :
    determinantCurvatureCoordinates (inverseChartPullback (determinantForm C i) a)
      (chartMetricDirections4 g q a) z p =
      determinantChartCurvature C i (extChartAt I a).symm z
        (chartMetricDirections4 g q a z (pairFirst p))
        (chartMetricDirections4 g q a z (pairSecond p)) := by
  have hd : fderiv ℝ (inverseChartPullback (determinantForm C i) a) z =
      fderiv ℝ (determinantChartForm C i (extChartAt I a).symm) z :=
    (inverseChartPullback_determinantForm_eventuallyEq C i a hzDomain).fderiv_eq
  simp only [determinantCurvatureCoordinates, determinantChartCurvature, hd]

end FourDimensions
end
end IndexTheory.Index.Spin4.BundleWeitzenbock4.Helpers


namespace IndexTheory.Index.Spin4.BundleWeitzenbock4
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open BundleSquareTransport4 BundleConnectionLaplacian4 DeterminantCurvature4
open TwoFormRepresentation4
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 1200000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- Smoothness of the actual positive bundle coordinates pulled into a fixed
base chart, including their canonical inclusion into the full spinor model. -/
theorem contDiffAt_positiveChartCoordinates
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ContDiffAt ℝ ∞ (fun y => (coreChartCoordinates (F := positiveSpinors)
      C.positiveRealCore i s ((extChartAt I a).symm y) : SpinorFiber)) z := by
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s) ((extChartAt I a).symm z) :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hz.2).mp s.contMDiff.contMDiffAt
  have hsfull : ContMDiffAt I 𝓘(ℝ, SpinorFiber) ∞
      (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s y : SpinorFiber))
        ((extChartAt I a).symm z) :=
    ((positiveSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.comp _ hscoord
  exact (hsfull.comp z ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz.1))).contDiffAt

/-- The corresponding genuine negative chart-coordinate smoothness. -/
theorem contDiffAt_negativeChartCoordinates
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ContDiffAt ℝ ∞ (fun y => (coreChartCoordinates (F := negativeSpinors)
      C.negativeRealCore i s ((extChartAt I a).symm y) : SpinorFiber)) z := by
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
      (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s) ((extChartAt I a).symm z) :=
    ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hz.2).mp s.contMDiff.contMDiffAt
  have hsfull : ContMDiffAt I 𝓘(ℝ, SpinorFiber) ∞
      (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s y : SpinorFiber))
        ((extChartAt I a).symm z) :=
    ((negativeSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.comp _ hscoord
  exact (hsfull.comp z ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz.1))).contDiffAt


variable [T2Space M] [SigmaCompactSpace M]

/-- Increasing frame-pair values of the actual alternating curvature of the
constructed connection on the original determinant line. -/
def determinantCurvatureInFrame (g : SmoothRiemannianMetric I M)
    (r : ∀ x : M, MetricTangentCoframe g x) (i : ι) (a : M)
    (z : E4) (p : Fin 6) : ℂ :=
  determinantChartCurvatureTwoForm C i (extChartAt I a).symm z
    ![chartMetricDirections4 g r a z (pairFirst p),
      chartMetricDirections4 g r a z (pairSecond p)]

/-- The actual operator curvature equals the scalar exterior derivative in
these frame directions; no curvature identification is supplied as a premise. -/
theorem determinantCurvatureInFrame_eq (g : SmoothRiemannianMetric I M)
    (r : ∀ x : M, MetricTangentCoframe g x) (i : ι) (a : M)
    {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) (p : Fin 6) :
    determinantCurvatureInFrame (C := C) g r i a z p =
      determinantChartCurvature C i (extChartAt I a).symm z
        (chartMetricDirections4 g r a z (pairFirst p))
        (chartMetricDirections4 g r a z (pairSecond p)) := by
  exact determinantChartCurvatureTwoForm_apply C i
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)) hz.2 _

/-- Every frame coefficient of the same determinant curvature is imaginary. -/
theorem determinantCurvatureInFrame_imaginary (g : SmoothRiemannianMetric I M)
    (r : ∀ x : M, MetricTangentCoframe g x) (i : ι) (a : M)
    {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) (p : Fin 6) :
    star (determinantCurvatureInFrame (C := C) g r i a z p) =
      -determinantCurvatureInFrame (C := C) g r i a z p := by
  rw [determinantCurvatureInFrame_eq g r i a hz]
  exact determinantChartCurvature_imaginary C i
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)) hz.2 _ _

/-- Holding the tangent frame and base chart fixed, the curvature coefficients
are independent of the determinant-line trivialization on its true overlap. -/
theorem determinantCurvatureInFrame_overlap (g : SmoothRiemannianMetric I M)
    (r : ∀ x : M, MetricTangentCoframe g x) (i j : ι) (a : M)
    {z : E4} (hi : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i))
    (hj : (extChartAt I a).symm z ∈ C.baseSet j) :
    determinantCurvatureInFrame (C := C) g r j a z =
      determinantCurvatureInFrame (C := C) g r i a z := by
  funext p
  unfold determinantCurvatureInFrame
  rw [determinantChartCurvatureTwoForm_overlap C i j
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hi.1)) hi.2 hj]


/-- The coefficient used in the moving-frame square is the actual alternating
curvature of the constructed determinant connection. -/
theorem determinantCurvatureCoordinates_eq_actual
    (g : SmoothRiemannianMetric I M) (r : ∀ x : M, MetricTangentCoframe g x)
    (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    determinantCurvatureCoordinates
        (inverseChartPullback (DeterminantConnection4.determinantForm C i) a)
        (chartMetricDirections4 g r a) z =
      determinantCurvatureInFrame (C := C) g r i a z := by
  funext p
  exact (Helpers.determinantCurvatureCoordinates_inverseChartPullback C g r i a hz p).trans
    (determinantCurvatureInFrame_eq g r i a hz p).symm

variable [BoundarylessManifold I M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive global Dirac square equals the intrinsic negative
metric trace of the connection Hessian, scalar curvature divided by four, and
one half of the actual determinant-curvature Clifford action, in every fixed
compatible bundle/base chart. No curvature or connection coefficients are supplied. -/
theorem geometricDiracMinusPlus_weitzenbock_chart
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let x := (extChartAt I a).symm z
    ((C.positiveCore.localTriv i ⟨x,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) x⟩).2 : SpinorFiber) =
      ((C.positiveCore.localTriv i ⟨x, positiveConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction
          (twoFormClifford (determinantCurvatureInFrame (C := C) g (q i) i a z))
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) := by
  dsimp only
  rw [geometricDiracMinusPlus_inverseChart g q hmatch hq s i a hz,
    geometricPositiveLaplacian_inverseChart g q hmatch hq s i a hz]
  have hα := (Helpers.contDiffAt_inverseChartPullback_determinantForm C i a hz).differentiableAt
    (by simp)
  have hs := (contDiffAt_positiveChartCoordinates s i a hz).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h := chartMetricDirac4_sq_expanded g (q i) a (C.isOpen_baseSet i) (hq i) hz hα hs
  rw [determinantCurvatureCoordinates_eq_actual g (q i) i a hz] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The actual negative global Dirac square equals the intrinsic negative
metric trace of the connection Hessian, scalar curvature divided by four, and
one half of the actual determinant-curvature Clifford action, in every fixed
compatible bundle/base chart. No curvature or connection coefficients are supplied. -/
theorem geometricDiracPlusMinus_weitzenbock_chart
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let x := (extChartAt I a).symm z
    ((C.negativeCore.localTriv i ⟨x,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) x⟩).2 : SpinorFiber) =
      ((C.negativeCore.localTriv i ⟨x, negativeConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction
          (twoFormClifford (determinantCurvatureInFrame (C := C) g (q i) i a z))
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) := by
  dsimp only
  rw [geometricDiracPlusMinus_inverseChart g q hmatch hq s i a hz,
    geometricNegativeLaplacian_inverseChart g q hmatch hq s i a hz]
  have hα := (Helpers.contDiffAt_inverseChartPullback_determinantForm C i a hz).differentiableAt
    (by simp)
  have hs := (contDiffAt_negativeChartCoordinates s i a hz).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h := chartMetricDirac4_sq_expanded g (q i) a (C.isOpen_baseSet i) (hq i) hz hα hs
  rw [determinantCurvatureCoordinates_eq_actual g (q i) i a hz] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- At every manifold point the original positive chiral square satisfies
the actual geometric formula. The selected chart index is fixed throughout
all derivatives in its curvature value; it is never differentiated. -/
theorem geometricDiracMinusPlus_weitzenbock
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    let i := C.indexAt x
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    ((C.positiveCore.localTriv i ⟨x,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) x⟩).2 : SpinorFiber) =
      ((C.positiveCore.localTriv i ⟨x, positiveConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction
          (twoFormClifford (determinantCurvatureInFrame (C := C) g (q i) i x (extChartAt I x x)))
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) := by
  have h := geometricDiracMinusPlus_weitzenbock_chart g q hmatch hq s (C.indexAt x) x
    (center_mem_metricChartFrameDomain (I := I) x (C.mem_baseSet_at x))
  have hc : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  dsimp only at h ⊢
  rw [hc] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- At every manifold point the original negative chiral square satisfies
the actual geometric formula. The selected chart index is fixed throughout
all derivatives in its curvature value; it is never differentiated. -/
theorem geometricDiracPlusMinus_weitzenbock
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    let i := C.indexAt x
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    ((C.negativeCore.localTriv i ⟨x,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) x⟩).2 : SpinorFiber) =
      ((C.negativeCore.localTriv i ⟨x, negativeConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction
          (twoFormClifford (determinantCurvatureInFrame (C := C) g (q i) i x (extChartAt I x x)))
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) := by
  have h := geometricDiracPlusMinus_weitzenbock_chart g q hmatch hq s (C.indexAt x) x
    (center_mem_metricChartFrameDomain (I := I) x (C.mem_baseSet_at x))
  have hc : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  dsimp only at h ⊢
  rw [hc] at h
  exact h

end
end IndexTheory.Index.Spin4.BundleWeitzenbock4
