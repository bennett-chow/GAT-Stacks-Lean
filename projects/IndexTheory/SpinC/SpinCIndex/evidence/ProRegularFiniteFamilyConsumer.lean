import SpinCIndex.evidence.ProFiniteLocalFamilyConsumer
import IndexTheory.Index.SpinCBundleDiracSmooth4
import SpinCIndex.evidence.ProLocalFamilyDataConsumer
import SpinCIndex.evidence.ProCompactCenterConsumer

/-! BOTH original chiral frame/jet families and a genuine smooth cutoff on
one actual framed exponential/density family. The same domain, radius, inverse
and original frames are retained. Original smooth connections stay explicit
upstream inputs; compact-cover assembly and uniform estimates remain open. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCompactCenterConsumer
open IndexTheory.SpinCIndex.ProFiniteLocalFamilyConsumer
namespace IndexTheory.SpinCIndex.ProRegularFiniteFamilyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)] in
/-- Pro's actual smooth frame columns give every model direction by finite
linearity. This merely consumes its regularity export; it does not construct
an original connection or replace the tangent spin-c frame. -/
theorem originalRegularFrame_all_columns
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (R : SpinCFrameRegularity4 A g q) (i : ι) (w : Model4) :
    ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q i p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M))
      (C.baseSet i) := by
  have hw : (∑ a : Fin 4, w a • EuclideanSpace.single a (1 : ℝ)) = w := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  have hs := ContMDiffOn.sum_section (s := Finset.univ)
    (t := fun a p => w a • ((q i p).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1))
    (fun a _ => (R.frame_smooth i a).const_smul_section (a := w a))
  convert hs using 1
  funext p
  congr 1
  calc
    _ = ((q i p).toContinuousLinearEquiv g).symm
        (∑ a : Fin 4, w a • EuclideanSpace.single a (1 : ℝ)) :=
      congrArg ((q i p).toContinuousLinearEquiv g).symm hw.symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

/-- The finite family factory consumes the SAME existing Pro smooth frame
regularity and chooses its geometry once, including on the empty manifold. -/
theorem exists_finite_originalLocalSpinorFamilies_of_regularity
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (R : SpinCFrameRegularity4 A g q)
    (B : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞) :
    ∃ data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (B c) A (C.indexAt c),
      ∃ V : M → Set M, ∃ centers : Finset M,
        (∀ c, IsOpen (V c) ∧ c ∈ V c ∧
          closure (V c) ⊆ (data c).centerDomain ∧ IsCompact (closure (V c))) ∧
        (∀ x, ∃ c ∈ centers, x ∈ V c) ∧
        (∀ x, ∃ c ∈ centers, x ∈ closure (V c)) :=
  exists_finite_originalLocalSpinorFamilies g hEnorm A q B hcovp hcovn
    (originalRegularFrame_all_columns g A q R)

#check @originalRegularFrame_all_columns
#print axioms originalRegularFrame_all_columns
#check @exists_finite_originalLocalSpinorFamilies_of_regularity
#print axioms exists_finite_originalLocalSpinorFamilies_of_regularity
end IndexTheory.SpinCIndex.ProRegularFiniteFamilyConsumer
