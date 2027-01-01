import IndexTheory.Index.SpinCBundleConnectionSmooth4
import DifferentialGeometry.Geometry.Metric.BilinearTrace

namespace IndexTheory.Index.Spin4.BundleConnectionLaplacian4.Helpers
noncomputable section
open DifferentialGeometry
open scoped BigOperators Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Negative diagonal trace in an actual metric coframe. -/
def negativeMetricTraceInCoframe {κ : Type*} [Fintype κ]
    (g : SmoothRiemannianMetric I M) (b : OrthonormalBasis κ ℝ E) {x : M}
    (q : MetricTangentCoframe g x)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] F) : F :=
  -(∑ a, B ((q.toContinuousLinearEquiv g).symm (b a))
    ((q.toContinuousLinearEquiv g).symm (b a)))

omit [FiniteDimensional ℝ E] in
/-- The metric trace is independent of both the orthonormal model basis and
the actual metric coframe. No symmetry of the bilinear map is assumed. -/
theorem negativeMetricTraceInCoframe_eq
    {κ ν : Type*} [Fintype κ] [Fintype ν]
    (g : SmoothRiemannianMetric I M)
    (b : OrthonormalBasis κ ℝ E) (c : OrthonormalBasis ν ℝ E) {x : M}
    (q p : MetricTangentCoframe g x)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] F) :
    negativeMetricTraceInCoframe g b q B = negativeMetricTraceInCoframe g c p B := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] F :=
    { toFun := fun v => (B v).toLinearMap
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro r v; ext z; simp }
  have hq (v : E) : q.symm v = (q.toContinuousLinearEquiv g).symm v := rfl
  have hp (v : E) : p.symm v = (p.toContinuousLinearEquiv g).symm v := rfl
  have h := (b.map q.symm).sum_bilinear_diag_eq (c.map p.symm) L
  simpa only [negativeMetricTraceInCoframe, OrthonormalBasis.map_apply, hq, hp, L,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe] using
    congrArg (fun v : F => -v) h

/-- The negative metric trace of an actual tangent-bilinear map, using the
existing pointwise metric coframe only to define the value. -/
def negativeMetricTrace (g : SmoothRiemannianMetric I M) {x : M}
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] F) : F :=
  negativeMetricTraceInCoframe g (stdOrthonormalBasis ℝ E) (defaultMetricTangentCoframe g x) B

/-- Any actual metric coframe computes the same intrinsic negative trace. -/
theorem negativeMetricTrace_eq {κ : Type*} [Fintype κ]
    (g : SmoothRiemannianMetric I M) (b : OrthonormalBasis κ ℝ E) {x : M}
    (q : MetricTangentCoframe g x)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] F) :
    negativeMetricTrace g B =
      -(∑ a, B ((q.toContinuousLinearEquiv g).symm (b a))
        ((q.toContinuousLinearEquiv g).symm (b a))) :=
  negativeMetricTraceInCoframe_eq g (stdOrthonormalBasis ℝ E) b
    (defaultMetricTangentCoframe g x) q B

end
end IndexTheory.Index.Spin4.BundleConnectionLaplacian4.Helpers


namespace IndexTheory.Index.Spin4.BundleConnectionLaplacian4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  [∀ x, IsTopologicalAddGroup (Z.Fiber x)] [∀ x, ContinuousSMul ℝ (Z.Fiber x)]
  (B : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))

/-- The actual `d+B` expression in one fixed bundle chart. -/
def localCovariantDerivative (i : ι) (s : M → F)
    (Y : ∀ x : M, TangentSpace I x) (x : M) : F :=
  mvfderiv I s x (Y x) + B i x (Y x) (s x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Germ equality is sufficient for replacement under the fixed-chart derivative. -/
theorem localCovariantDerivative_congr (i : ι) {s t : M → F}
    (Y : ∀ x : M, TangentSpace I x) {x : M} (h : s =ᶠ[𝓝 x] t) :
    localCovariantDerivative B i s Y x = localCovariantDerivative B i t Y x := by
  have hd : mvfderiv I s x = mvfderiv I t x := by
    unfold mvfderiv
    rw [h.mfderiv_eq]
    rfl
  simp only [localCovariantDerivative, hd, h.self_of_nhds]

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the genuine covariant Hessian, with the connection on the
base tangent bundle supplying the correction term. The chart index is fixed. -/
theorem coreChartCovariantDerivative_hessian_localFormula
    (hB : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ X : TangentSpace I x,
      mvfderiv I (Z.coordChange i j) x X + (B j x X).comp (Z.coordChange i j x) =
        (Z.coordChange i j x).comp (B i x X))
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (s : ContMDiffSection I F ∞ Z.Fiber) {Y : ∀ x : M, TangentSpace I x} {x : M}
    (hDs : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, coreChartCovariantDerivative Z B s y⟩ :
        TotalSpace (E →L[ℝ] F) (fun y => TangentSpace I y →L[ℝ] Z.Fiber y))) x)
    (hY : MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (i : ι) (hx : x ∈ Z.baseSet i) (X : TangentSpace I x) :
    Z.coordChange (Z.indexAt x) i x
      ((coreChartCovariantDerivative Z B).hessian base s x X (Y x)) =
      mvfderiv I (localCovariantDerivative B i (coreChartCoordinates Z i s) Y) x X +
        B i x X (localCovariantDerivative B i (coreChartCoordinates Z i s) Y x) -
        (mvfderiv I (coreChartCoordinates Z i s) x (base Y x X) +
          B i x (base Y x X) (coreChartCoordinates Z i s x)) := by
  have hinner := hDs.clm_bundle_apply hY
  have heq : coreChartCoordinates Z i
      (fun y => coreChartCovariantDerivative Z B s y (Y y)) =ᶠ[𝓝 x]
        localCovariantDerivative B i (coreChartCoordinates Z i s) Y := by
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
    exact coreChartCovariantDerivative_localFormula Z B hB s.mdifferentiableAt i hy (Y y)
  have hd : mvfderiv I (coreChartCoordinates Z i
      (fun y => coreChartCovariantDerivative Z B s y (Y y))) x =
      mvfderiv I (localCovariantDerivative B i (coreChartCoordinates Z i s) Y) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  rw [CovariantDerivative.hessian_apply _ _ hDs hY X, map_sub,
    coreChartCovariantDerivative_localFormula Z B hB hinner i hx X,
    coreChartCovariantDerivative_localFormula Z B hB s.mdifferentiableAt i hx,
    hd, heq.self_of_nhds]

end Core

section Chiral
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)

private instance positiveRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup positiveSpinors)
private instance negativeRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup negativeSpinors)
private instance positiveRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ positiveSpinors)
private instance negativeRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ negativeSpinors)

/-- Fixed-chart expression of a rough Laplacian. The correction is the
actual Levi-Civita derivative of the moving frame, not a normal-frame premise. -/
def localConnectionLaplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (i : ι) (s : M → F) (x : M) : F :=
  -∑ a : Fin 4,
    let Y := fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
    let X := Y x
    let Z := DifferentialGeometry.Geometry.Connection.LeviCivita g Y x X
    mvfderiv I (localCovariantDerivative B i s Y) x X +
      B i x X (localCovariantDerivative B i s Y x) -
      (mvfderiv I s x Z + B i x Z (s x))

/-- The genuine negative metric trace of the induced positive Hom Hessian.
Its definition uses no local bundle index or smooth coframe choice. -/
def positiveConnectionLaplacian (s : ∀ x, C.positiveCore.Fiber x) (x : M) :
    C.positiveCore.Fiber x :=
  Helpers.negativeMetricTrace g
    (A.positiveCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x)

/-- The same negative trace on the original negative spinor fibers. -/
def negativeConnectionLaplacian (s : ∀ x, C.negativeCore.Fiber x) (x : M) :
    C.negativeCore.Fiber x :=
  Helpers.negativeMetricTrace g
    (A.negativeCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x)

/-- Any pointwise orthonormal coframe computes the intrinsic positive trace. -/
theorem positiveConnectionLaplacian_eq (s : ∀ x, C.positiveCore.Fiber x) (x : M)
    (q : MetricTangentCoframe g x) :
    positiveConnectionLaplacian A g s x = -∑ a : Fin 4,
      A.positiveCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) := by
  simpa only [positiveConnectionLaplacian, EuclideanSpace.basisFun_apply] using
    Helpers.negativeMetricTrace_eq g (EuclideanSpace.basisFun (Fin 4) ℝ) q
      (A.positiveCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x)

theorem negativeConnectionLaplacian_eq (s : ∀ x, C.negativeCore.Fiber x) (x : M)
    (q : MetricTangentCoframe g x) :
    negativeConnectionLaplacian A g s x = -∑ a : Fin 4,
      A.negativeCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) := by
  simpa only [negativeConnectionLaplacian, EuclideanSpace.basisFun_apply] using
    Helpers.negativeMetricTrace_eq g (EuclideanSpace.basisFun (Fin 4) ℝ) q
      (A.negativeCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x)

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive negative Hessian trace has the fixed-chart moving-frame
formula, using only the proved connection regularity and local frame smoothness. -/
theorem positiveConnectionLaplacian_localFormula [I.Boundaryless]
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.positiveCore.localTriv i ⟨x, positiveConnectionLaplacian A g s x⟩).2 =
      localConnectionLaplacian g A.positiveForm q i
        (coreChartCoordinates C.positiveRealCore i s) x := by
  change C.positiveRealCore.coordChange (C.positiveRealCore.indexAt x) i x
    (positiveConnectionLaplacian A g s x) = _
  rw [positiveConnectionLaplacian_eq A g s x (q i x), map_neg, map_sum]
  unfold localConnectionLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply coreChartCovariantDerivative_hessian_localFormula C.positiveRealCore A.positiveForm
    A.positiveForm_overlap (DifferentialGeometry.Geometry.Connection.LeviCivita g) s
  · exact (BundleConnectionSmooth4.contMDiff_positiveCovariantDerivative A g q R
      s.contMDiff).mdifferentiableAt (by simp)
  · exact ((R.frame_smooth i a).contMDiffAt
      ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
  · exact hx

set_option backward.isDefEq.respectTransparency false in
/-- The actual negative negative Hessian trace has the fixed-chart moving-frame
formula, using only the proved connection regularity and local frame smoothness. -/
theorem negativeConnectionLaplacian_localFormula [I.Boundaryless]
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    (C.negativeCore.localTriv i ⟨x, negativeConnectionLaplacian A g s x⟩).2 =
      localConnectionLaplacian g A.negativeForm q i
        (coreChartCoordinates C.negativeRealCore i s) x := by
  change C.negativeRealCore.coordChange (C.negativeRealCore.indexAt x) i x
    (negativeConnectionLaplacian A g s x) = _
  rw [negativeConnectionLaplacian_eq A g s x (q i x), map_neg, map_sum]
  unfold localConnectionLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply coreChartCovariantDerivative_hessian_localFormula C.negativeRealCore A.negativeForm
    A.negativeForm_overlap (DifferentialGeometry.Geometry.Connection.LeviCivita g) s
  · exact (BundleConnectionSmooth4.contMDiff_negativeCovariantDerivative A g q R
      s.contMDiff).mdifferentiableAt (by simp)
  · exact ((R.frame_smooth i a).contMDiffAt
      ((C.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
  · exact hx

omit [T2Space M] in
/-- The Levi-Civita correction is exactly the column Cartan coefficient
expansion in the original tangent fiber. -/
theorem leviCivita_frame_correction
    (q : ∀ y : M, MetricTangentCoframe g y) {x : M}
    (hq : ∀ u : E4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) (a : Fin 4) :
    DifferentialGeometry.Geometry.Connection.LeviCivita g
        (fun y => ((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) x X =
      ∑ k : Fin 4, realEndMatrix (leviCivitaCartanForm g q x X) k a •
        ((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1) := by
  apply ((q x).toContinuousLinearEquiv g).injective
  rw [← leviCivitaCartanForm_apply g q hq X]
  simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  simpa only [realEndMatrix, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
      (leviCivitaCartanForm g q x X (EuclideanSpace.single a 1))).symm

omit [T2Space M] in
/-- The same fixed-chart Laplacian has precisely the column-Cartan correction
used by the moving-frame square, with no vanishing-frame-jet hypothesis. -/
theorem localConnectionLaplacian_eq_cartan {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (i : ι) (s : M → F) {x : M}
    (hq : ∀ u : E4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x) :
    localConnectionLaplacian g B q i s x =
      -∑ a : Fin 4,
        let Y := fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
        let X := Y x
        let Z := ∑ k : Fin 4, realEndMatrix (leviCivitaCartanForm g (q i) x X) k a •
          ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1)
        mvfderiv I (localCovariantDerivative B i s Y) x X +
          B i x X (localCovariantDerivative B i s Y x) -
          (mvfderiv I s x Z + B i x Z (s x)) := by
  unfold localConnectionLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [leviCivita_frame_correction g (q i) hq]

end Chiral

section ConstructedGeometry
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The actual Levi-Civita/same-determinant positive connection supplies every
regularity premise of the intrinsic Laplacian's chart comparison. -/
theorem geometricPositiveConnectionLaplacian_localFormula
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    (C.positiveCore.localTriv i ⟨x, positiveConnectionLaplacian A g s x⟩).2 =
      localConnectionLaplacian g A.positiveForm q i
        (coreChartCoordinates C.positiveRealCore i s) x :=
  positiveConnectionLaplacian_localFormula
    (BundleDiracComposition4.geometricForms g q hmatch hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq) s i hx

/-- The actual Levi-Civita/same-determinant negative connection supplies every
regularity premise of the intrinsic Laplacian's chart comparison. -/
theorem geometricNegativeConnectionLaplacian_localFormula
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    (C.negativeCore.localTriv i ⟨x, negativeConnectionLaplacian A g s x⟩).2 =
      localConnectionLaplacian g A.negativeForm q i
        (coreChartCoordinates C.negativeRealCore i s) x :=
  negativeConnectionLaplacian_localFormula
    (BundleDiracComposition4.geometricForms g q hmatch hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq) s i hx

end ConstructedGeometry
end
end IndexTheory.Index.Spin4.BundleConnectionLaplacian4
