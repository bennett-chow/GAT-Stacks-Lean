import IndexTheory.Index.SpinCLeviCivita4
import IndexTheory.Index.SpinCDeterminantConnection4

/-!
# Fixed-chart formulas for global chiral Dirac compositions

Both actual global chiral compositions equal the corresponding iterated
fixed-chart expressions. Neighborhood equality justifies replacement under
the outer derivative, and smoothness of the inner bundle-valued output is
proved from geometric regularity. The chart index stays fixed when the base
point varies.

The geometric specialization constructs the tangent and determinant forms
from the actual Levi-Civita connection and the same-cocycle determinant
connection. This file does not identify the intrinsic Hessian trace or
assert the global Weitzenböck formula.
-/

namespace IndexTheory.Index.Spin4.BundleDiracComposition4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The positive chart operator on model-fiber functions, with the original
base manifold and a fixed bundle-chart index. -/
def localDiracPlus (i : ι) (s : M → positiveSpinors) (x : M) : negativeSpinors :=
  ∑ a : Fin 4, chiralSymbolPlus (EuclideanSpace.single a 1)
    (mvfderiv I s x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
      A.positiveForm i x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        (s x))

/-- The negative chart operator, on the same fixed chart and frame. -/
def localDiracMinus (i : ι) (s : M → negativeSpinors) (x : M) : positiveSpinors :=
  ∑ a : Fin 4, chiralSymbolMinus (EuclideanSpace.single a 1)
    (mvfderiv I s x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
      A.negativeForm i x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        (s x))

theorem localDiracPlus_congr (i : ι) {s t : M → positiveSpinors} {x : M}
    (h : s =ᶠ[𝓝 x] t) : localDiracPlus A g q i s x = localDiracPlus A g q i t x := by
  have hd : mvfderiv I s x = mvfderiv I t x := by
    unfold mvfderiv
    rw [h.mfderiv_eq]
    rfl
  simp only [localDiracPlus, hd, h.self_of_nhds]

theorem localDiracMinus_congr (i : ι) {s t : M → negativeSpinors} {x : M}
    (h : s =ᶠ[𝓝 x] t) : localDiracMinus A g q i s x = localDiracMinus A g q i t x := by
  have hd : mvfderiv I s x = mvfderiv I t x := by
    unfold mvfderiv
    rw [h.mfderiv_eq]
    rfl
  simp only [localDiracMinus, hd, h.self_of_nhds]

/-- Coordinates of the actual positive global Dirac operator agree on a
whole open chart with its fixed-index local expression. -/
theorem bundleDiracPlus_eventually_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    coreChartCoordinates C.negativeRealCore i (bundleDiracPlus A g q s) =ᶠ[𝓝 x]
      localDiracPlus A g q i (coreChartCoordinates C.positiveRealCore i s) := by
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact bundleDiracPlus_localFormula A g q hmatch s.mdifferentiableAt i hy

/-- The same genuine chart identity for the negative global operator. -/
theorem bundleDiracMinus_eventually_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    coreChartCoordinates C.positiveRealCore i (bundleDiracMinus A g q s) =ᶠ[𝓝 x]
      localDiracMinus A g q i (coreChartCoordinates C.negativeRealCore i s) := by
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact bundleDiracMinus_localFormula A g q hmatch s.mdifferentiableAt i hy

/-- The actual global `D⁻D⁺` is the iterated fixed-chart operator. The inner
Dirac output is proved smooth by the geometric regularity theorem. -/
theorem bundleDiracMinusPlus_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.positiveCore.localTriv i ⟨x, bundleDiracMinus A g q (bundleDiracPlus A g q s) x⟩).2 =
      localDiracMinus A g q i
        (localDiracPlus A g q i (coreChartCoordinates C.positiveRealCore i s)) x := by
  have hs := (contMDiff_bundleDiracPlus A g q hmatch R s x).mdifferentiableAt
    (by simp)
  exact (bundleDiracMinus_localFormula A g q hmatch hs i hx).trans
    (localDiracMinus_congr A g q i (bundleDiracPlus_eventually_local A g q hmatch s i hx))

/-- The corresponding actual global `D⁺D⁻` comparison on negative sections. -/
theorem bundleDiracPlusMinus_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.negativeCore.localTriv i ⟨x, bundleDiracPlus A g q (bundleDiracMinus A g q s) x⟩).2 =
      localDiracPlus A g q i
        (localDiracMinus A g q i (coreChartCoordinates C.negativeRealCore i s)) x := by
  have hs := (contMDiff_bundleDiracMinus A g q hmatch R s x).mdifferentiableAt
    (by simp)
  exact (bundleDiracPlus_localFormula A g q hmatch hs i hx).trans
    (localDiracPlus_congr A g q i (bundleDiracMinus_eventually_local A g q hmatch s i hx))


/-- The comparison applies to the composition of the actual complex-linear
maps between the original smooth-section modules. -/
theorem smoothBundleDiracMinusPlus_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.positiveCore.localTriv i ⟨x,
      ((smoothBundleDiracMinus A g q hmatch R).comp
        (smoothBundleDiracPlus A g q hmatch R)) s x⟩).2 =
      localDiracMinus A g q i
        (localDiracPlus A g q i (coreChartCoordinates C.positiveRealCore i s)) x :=
  bundleDiracMinusPlus_local A g q hmatch R s i hx

/-- The reversed smooth-section composition has the same exact chart
comparison on the negative chiral bundle. -/
theorem smoothBundleDiracPlusMinus_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.negativeCore.localTriv i ⟨x,
      ((smoothBundleDiracPlus A g q hmatch R).comp
        (smoothBundleDiracMinus A g q hmatch R)) s x⟩).2 =
      localDiracPlus A g q i
        (localDiracMinus A g q i (coreChartCoordinates C.negativeRealCore i s)) x :=
  bundleDiracPlusMinus_local A g q hmatch R s i hx


section ConstructedConnection
variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The actual Levi-Civita tangent forms and the constructed unitary
connection on the same determinant line; no connection forms are supplied. -/
def geometricForms
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) : SpinCConnectionForms4 C :=
  leviCivitaSpinCConnectionForms g q hmatch hq
    (DeterminantConnection4.determinantForm C)
    (fun i _x hx X => DeterminantConnection4.determinantForm_imaginary C i hx X)
    (fun i j _x hx X => DeterminantConnection4.determinantForm_overlap C i j hx X)

/-- The complete coefficient regularity contract follows from the actual
frame, Levi-Civita, and determinant producers. -/
theorem geometricForms_regularity
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) : SpinCFrameRegularity4 (geometricForms g q hmatch hq) g q :=
  leviCivitaSpinCConnectionForms_regularity g q hmatch hq
    (DeterminantConnection4.determinantForm C)
    (fun i _x hx X => DeterminantConnection4.determinantForm_imaginary C i hx X)
    (fun i j _x hx X => DeterminantConnection4.determinantForm_overlap C i j hx X)
    (fun i a => DeterminantConnection4.contMDiffOn_determinantForm_apply C i
      (hq i (EuclideanSpace.single a 1)))

/-- The line connection used by the geometric spin-c data is literally the
constructed smooth unitary connection on the original determinant bundle. -/
theorem geometricForms_determinantConnection_eq
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) :
    (geometricForms g q hmatch hq).determinantCovariantDerivative =
      DeterminantConnection4.determinantConnection C := rfl

/-- The actual geometric positive Dirac square, transported to any original
bundle chart, with both connection coefficients constructed. -/
theorem geometricDiracMinusPlus_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    let A := geometricForms g q hmatch hq
    (C.positiveCore.localTriv i ⟨x, bundleDiracMinus A g q (bundleDiracPlus A g q s) x⟩).2 =
      localDiracMinus A g q i
        (localDiracPlus A g q i (coreChartCoordinates C.positiveRealCore i s)) x :=
  bundleDiracMinusPlus_local (geometricForms g q hmatch hq) g q hmatch
    (geometricForms_regularity g q hmatch hq) s i hx

/-- The actual geometric negative Dirac square has the same fixed-chart
comparison with the two chiral directions reversed. -/
theorem geometricDiracPlusMinus_local [I.Boundaryless]
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    let A := geometricForms g q hmatch hq
    (C.negativeCore.localTriv i ⟨x, bundleDiracPlus A g q (bundleDiracMinus A g q s) x⟩).2 =
      localDiracPlus A g q i
        (localDiracMinus A g q i (coreChartCoordinates C.negativeRealCore i s)) x :=
  bundleDiracPlusMinus_local (geometricForms g q hmatch hq) g q hmatch
    (geometricForms_regularity g q hmatch hq) s i hx

end ConstructedConnection

end
end IndexTheory.Index.Spin4.BundleDiracComposition4
