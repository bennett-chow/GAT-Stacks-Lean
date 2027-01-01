import Continuation.DeterminantCurvature.Donor.DeterminantChartPullback
import Continuation.DeterminantCurvature.Donor.RealExteriorDerivative
import Continuation.DeterminantCurvature.Donor.PerturbedGeometricForms
import Continuation.DeterminantCurvature.Donor.DeterminantOperatorOverlap

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
namespace IndexTheory.Index.Spin4.VariationWeitzenbock4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open BundleSquareTransport4 DeterminantCurvature4
open scoped Manifold ContDiff Topology
section ActualDeterminant
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private instance determinantTopologicalAdd :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance determinantSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance determinantMemAtlas (i : ι) :
    MemTrivializationAtlas (C.determinantRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
private instance determinantComplexMemAtlas (i : ι) :
    MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i, rfl⟩⟩

omit [IsManifold I ∞ M] in
/-- The actual determinant connection has the given affine coefficient in
its original line chart, derived from the genuine core connection. -/
theorem determinantCovariantDerivative_connectionForm (A : SpinCConnectionForms4 C)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (X : TangentSpace I x) (v : ℂ) :
    A.determinantCovariantDerivative.connectionForm (C.determinantCore.localTriv i) x X v =
      A.determinantForm i x X * v :=
  coreChartCovariantDerivative_connectionForm C.determinantRealCore A.determinantOperatorForm
    A.determinantOperatorForm_overlap i hx X v

variable [FiniteDimensional ℝ E]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The inverse-chart connection coefficient is the actual pullback of the
same determinant one-form, acting by scalar multiplication. -/
theorem determinantCovariantDerivative_chartConnectionForm (A : SpinCConnectionForms4 C)
    (i : ι) (a : M) {z : E} (hx : (extChartAt I a).symm z ∈ C.baseSet i) :
    chartConnectionForm A.determinantCovariantDerivative (C.determinantCore.localTriv i)
        (extChartAt I a).symm z =
      scalarOperatorForm (inverseChartPullback (A.determinantForm i) a) z := by
  ext X v
  change A.determinantCovariantDerivative.connectionForm (C.determinantCore.localTriv i)
    ((extChartAt I a).symm z) _ v = _
  rw [determinantCovariantDerivative_connectionForm A i hx]
  rfl

end ActualDeterminant

section SmoothPerturbation
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless]

/-- Operator-valued smoothness of the actual cotangent pullback, using the
smooth Hom section and the smooth tangent map of the local inverse chart. -/
theorem contDiffAt_inverseChartPullback_realOneForm
    (b : SmoothRealOneForm (I := I) (M := M)) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) :
    ContDiffAt ℝ ∞ (inverseChartPullback b a) z := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hs : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y : E4 => (⟨y, (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, E4)) y).symm X⟩ : TangentBundle 𝓘(ℝ, E4) E4)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hX := (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hs.contMDiffAt hf
  have h := (b.contMDiff.contMDiffAt.comp z hf).clm_bundle_apply hX
  exact (contMDiffAt_totalSpace.mp h).2


variable {ι : Type*} {C : SpinCCocycle4 I M ι}

omit [I.Boundaryless] in
/-- Pullback of the actual perturbed determinant form, with its full line
weight and the same genuine real cotangent section. -/
theorem inverseChartPullback_addImaginary (A : SpinCConnectionForms4 C)
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) :
    inverseChartPullback
        ((A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b)).determinantForm i)
        a =
      fun z => inverseChartPullback (A.determinantForm i) a z +
        imaginaryInclusion.comp (inverseChartPullback b a z) := by
  funext z
  ext X
  rfl

end SmoothPerturbation

section PerturbedCurvature
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- The explicit pullback of the actual perturbed determinant coefficient. -/
def perturbedDeterminantChartForm (C : SpinCCocycle4 I M ι)
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) (z : E4) : E4 →L[ℝ] ℂ :=
  inverseChartPullback (DeterminantConnection4.determinantForm C i) a z +
    imaginaryInclusion.comp (inverseChartPullback b a z)

theorem contDiffAt_perturbedDeterminantChartForm
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ContDiffAt ℝ ∞ (perturbedDeterminantChartForm C b i a) z :=
  (BundleWeitzenbock4.Helpers.contDiffAt_inverseChartPullback_determinantForm C i a hz).add
    (contDiffAt_const.clm_comp (contDiffAt_inverseChartPullback_realOneForm b a hz.1))


variable (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

omit [I.Boundaryless] in
theorem inverseChartPullback_perturbedGeometricForms
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) :
    inverseChartPullback ((perturbedGeometricForms g q hmatch hq b).determinantForm i) a =
      perturbedDeterminantChartForm C b i a :=
  inverseChartPullback_addImaginary (BundleDiracComposition4.geometricForms g q hmatch hq) b i a

/-- Curvature of the actual perturbed connection on the same determinant
line is `F_ref + i db`, evaluated in its actual inverse-chart coefficient. -/
theorem perturbedDeterminantConnection_curvature
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) (X Y : E4) (v : ℂ) :
    connectionFormCurvature
      (chartConnectionForm (perturbedGeometricForms g q hmatch hq b).determinantCovariantDerivative
        (C.determinantCore.localTriv i) (extChartAt I a).symm) z X Y v =
      (determinantChartCurvature C i (extChartAt I a).symm z X Y +
        Complex.I * (realExteriorDerivative (inverseChartPullback b a) z X Y : ℂ)) * v := by
  have heq : chartConnectionForm
      (perturbedGeometricForms g q hmatch hq b).determinantCovariantDerivative
      (C.determinantCore.localTriv i) (extChartAt I a).symm =ᶠ[𝓝 z]
      scalarOperatorForm (perturbedDeterminantChartForm C b i a) := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz]
      with y hy
    rw [determinantCovariantDerivative_chartConnectionForm _ i a hy.2,
      inverseChartPullback_perturbedGeometricForms g q hmatch hq b i a]
  have hα := (BundleWeitzenbock4.Helpers.contDiffAt_inverseChartPullback_determinantForm
    C i a hz).differentiableAt (by simp)
  have hβ := (contDiffAt_inverseChartPullback_realOneForm b a hz.1).differentiableAt (by simp)
  rw [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]
  rw [← connectionFormCurvature, connectionFormCurvature_scalar
    ((contDiffAt_perturbedDeterminantChartForm b i a hz).differentiableAt (by simp))]
  change (fderiv ℝ (fun y => inverseChartPullback (DeterminantConnection4.determinantForm C i) a y +
      imaginaryInclusion.comp (inverseChartPullback b a y)) z X Y -
    fderiv ℝ (fun y => inverseChartPullback (DeterminantConnection4.determinantForm C i) a y +
      imaginaryInclusion.comp (inverseChartPullback b a y)) z Y X) * v = _
  rw [exteriorDerivative_add_imaginary hα hβ]
  have hd : fderiv ℝ (inverseChartPullback (DeterminantConnection4.determinantForm C i) a) z =
      fderiv ℝ (determinantChartForm C i (extChartAt I a).symm) z :=
    (BundleWeitzenbock4.Helpers.inverseChartPullback_determinantForm_eventuallyEq
      C i a hz).fderiv_eq
  rw [hd]
  rfl

end PerturbedCurvature
end IndexTheory.Index.Spin4.VariationWeitzenbock4
end
