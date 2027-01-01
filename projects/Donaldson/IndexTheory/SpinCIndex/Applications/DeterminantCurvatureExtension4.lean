import IndexTheory.SpinCIndex.Applications.DeterminantAngularCutoff4
import IndexTheory.SpinCIndex.Applications.DeterminantAngularFirstChern4
import SpinCIndex.evidence.ProDeterminantClosednessConsumer

/-! A genuine global smooth extension of d(rho*Psi_A) on the original determinant total space. It is closed and its actual zero-section pullback is the same supplied c_A. Positive Thom normalization and the integral-class image are not asserted here. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantCurvatureExtension4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantGlobalAngular4 DeterminantAngularSmooth4 DeterminantAngularCutoff4
open DeterminantAngularFirstChern4 DeterminantTotalSpaceGeometry4
open ProSuppliedConnectionConsumer ProDeterminantClosednessConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J" => I.prod 𝓘(ℝ, ℂ)
local notation "P" => puncturedTotalSpace C

/-- The actual cutoff multiple rho*Psi on the punctured original bundle. -/
def cutoffAngularForm : DifferentialForm J P 1 :=
  angularForm A g q RA - DifferentialForm.pullback
    (Subtype.val : P → C.determinantCore.TotalSpace) contMDiff_subtype_val
    (complementaryAngularForm A g q RA)

theorem cutoffAngularForm_apply (p : P) (v : Fin 1 → TangentSpace J p) :
    cutoffAngularForm A g q RA p v = fiberCutoff C p.val * angularForm A g q RA p v := by
  change angularCovector A p.val
      (mfderiv J J (Subtype.val : P → C.determinantCore.TotalSpace) p (v 0)) +
    (-1 : ℝ) * ((1 - fiberCutoff C p.val) * angularCovector A p.val
      (mfderiv J J (Subtype.val : P → C.determinantCore.TotalSpace) p (v 0))) =
    fiberCutoff C p.val * angularCovector A p.val
      (mfderiv J J (Subtype.val : P → C.determinantCore.TotalSpace) p (v 0))
  ring

/-- The extended complementary form vanishes on the original zero section. -/
theorem complementaryAngularForm_pullback_zeroSection :
    DifferentialForm.pullback (Bundle.zeroSection ℂ C.determinantCore.Fiber)
      (zeroSection_contMDiff C) (complementaryAngularForm A g q RA) = 0 := by
  ext x v
  change complementaryAngularForm A g q RA (Bundle.zeroSection ℂ C.determinantCore.Fiber x)
    (fun j => mfderiv I J (Bundle.zeroSection ℂ C.determinantCore.Fiber) x (v j)) = 0
  exact complementaryAngularForm_zeroSection A g q RA x _

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- Actual smooth two-form on the whole original total space. Its positive
Thom normalization and integral-class comparison remain separate obligations. -/
def cutoffCurvatureForm : DifferentialForm J C.determinantCore.TotalSpace 2 :=
  DifferentialForm.pullback (fun p : C.determinantCore.TotalSpace => p.proj)
    (projection_contMDiff C) (suppliedFirstChernForm g q hm hq A RA) -
  DifferentialForm.exteriorDerivative (complementaryAngularForm A g q RA)

/-- The global extension agrees with d(rho*Psi) on the actual punctured bundle. -/
theorem cutoffCurvatureForm_punctured :
    DifferentialForm.pullback (Subtype.val : P → C.determinantCore.TotalSpace)
      contMDiff_subtype_val (cutoffCurvatureForm A g q RA hm hq) =
      DifferentialForm.exteriorDerivative (cutoffAngularForm A g q RA) := by
  change (DifferentialForm.pullbackLinearMap
      (Subtype.val : P → C.determinantCore.TotalSpace) contMDiff_subtype_val 2)
    (_ - _) = _
  rw [map_sub]
  change DifferentialForm.pullback (Subtype.val : P → C.determinantCore.TotalSpace)
      contMDiff_subtype_val (DifferentialForm.pullback
        (fun p : C.determinantCore.TotalSpace => p.proj) (projection_contMDiff C)
        (suppliedFirstChernForm g q hm hq A RA)) -
    DifferentialForm.pullback (Subtype.val : P → C.determinantCore.TotalSpace)
      contMDiff_subtype_val (DifferentialForm.exteriorDerivative (complementaryAngularForm A g q RA)) = _
  rw [← DifferentialForm.pullback_comp, DifferentialForm.exteriorDerivative_pullback]
  simp only [Function.comp_def]
  rw [← angularForm_exterior_eq_pullback A g q RA hm hq]
  exact ((DifferentialForm.exteriorDerivativeLinearMap (IM := J) (M := P) 1).map_sub _ _).symm

/-- Closedness follows from the existing genuine curvature closedness and d squared zero. -/
theorem cutoffCurvatureForm_isClosed :
    DifferentialForm.isClosed (cutoffCurvatureForm A g q RA hm hq) := by
  change (DifferentialForm.exteriorDerivativeLinearMap (IM := J)
    (M := C.determinantCore.TotalSpace) 2) (_ - _) = 0
  rw [map_sub]
  change DifferentialForm.exteriorDerivative (DifferentialForm.pullback
      (fun p : C.determinantCore.TotalSpace => p.proj) (projection_contMDiff C)
      (suppliedFirstChernForm g q hm hq A RA)) -
    DifferentialForm.exteriorDerivative (DifferentialForm.exteriorDerivative
      (complementaryAngularForm A g q RA)) = 0
  rw [← DifferentialForm.exteriorDerivative_pullback, DifferentialForm.exteriorDerivative_sq]
  have hc := suppliedFirstChernForm_isClosed g q hm hq A RA
  change DifferentialForm.exteriorDerivative (suppliedFirstChernForm g q hm hq A RA) = 0 at hc
  rw [hc, sub_zero]
  exact (DifferentialForm.pullbackLinearMap
    (fun p : C.determinantCore.TotalSpace => p.proj) (projection_contMDiff C) 3).map_zero

/-- Pullback by the original zero section recovers the very same curvature form. -/
theorem cutoffCurvatureForm_zeroSection :
    DifferentialForm.pullback (Bundle.zeroSection ℂ C.determinantCore.Fiber)
      (zeroSection_contMDiff C) (cutoffCurvatureForm A g q RA hm hq) =
      suppliedFirstChernForm g q hm hq A RA := by
  change (DifferentialForm.pullbackLinearMap (Bundle.zeroSection ℂ C.determinantCore.Fiber)
    (zeroSection_contMDiff C) 2) (_ - _) = _
  rw [map_sub]
  change DifferentialForm.pullback (Bundle.zeroSection ℂ C.determinantCore.Fiber)
      (zeroSection_contMDiff C) (DifferentialForm.pullback
        (fun p : C.determinantCore.TotalSpace => p.proj) (projection_contMDiff C)
        (suppliedFirstChernForm g q hm hq A RA)) -
    DifferentialForm.pullback (Bundle.zeroSection ℂ C.determinantCore.Fiber)
      (zeroSection_contMDiff C) (DifferentialForm.exteriorDerivative (complementaryAngularForm A g q RA)) = _
  rw [← DifferentialForm.pullback_comp, DifferentialForm.exteriorDerivative_pullback,
    complementaryAngularForm_pullback_zeroSection]
  change DifferentialForm.pullback (id : M → M) contMDiff_id
    (suppliedFirstChernForm g q hm hq A RA) -
      (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 1) 0 = _
  rw [DifferentialForm.pullback_id, map_zero, sub_zero]

end IndexTheory.SpinCIndex.DeterminantCurvatureExtension4
