import IndexTheory.SpinCIndex.Applications.DeterminantAngularManifoldPullback4
import IndexTheory.SpinCIndex.Applications.DeterminantLocalChart4
import IndexTheory.SpinCIndex.Applications.DeterminantCurvatureExtension4

/-! The actual local determinant connection one-form on the entire original chart base, constructed by the constant-one unit section. Its coefficient and exterior derivative are proved for the same supplied connection. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantChartConnection4
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open DeterminantLocalChart4 DeterminantAngularSmooth4 DeterminantGlobalAngular4
open DeterminantAngularManifoldPullback4 DeterminantTotalSpaceGeometry4
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "IT" => I.prod 𝓘(ℝ, ℂ)

def localConnectionForm (i : ι) : DifferentialForm I (chartBase C i) 1 :=
  DifferentialForm.pullback (unitSection C i) (unitSection_contMDiff C i)
    (angularForm A g q RA)

theorem localConnectionForm_apply (i : ι) (x : chartBase C i)
    (v : Fin 1 → TangentSpace I x) :
    localConnectionForm A g q RA i x v =
      (-1 / (2 * Real.pi)) * (A.determinantForm i x.val
        (mfderiv I I (Subtype.val : chartBase C i → M) x (v 0))).im := by
  let f : chartBase C i → C.determinantCore.TotalSpace :=
    fun y => (unitSection C i y).val
  have hf : ContMDiff I IT ∞ f :=
    contMDiff_subtype_val.comp (unitSection_contMDiff C i)
  have hp : (fun y => (f y).proj) = (Subtype.val : chartBase C i → M) :=
    funext fun y => chartEmbedding_proj C i (y,1)
  have hc : (fun y => (C.determinantCore.localTriv i (f y)).2) = fun _ => (1 : ℂ) :=
    funext fun y => congrArg Prod.snd (chartEmbedding_localTriv C i (y,1))
  have h := angularCovector_manifold_pullback A i (hf x)
    (show (f x).proj ∈ C.baseSet i from (by rw [congrFun hp x]; exact x.property))
    (unitSection C i x).property
  have he := congrArg (fun L => L (v 0)) h
  erw [hc, mvfderiv_const, hp, congrFun hp x] at he
  have hd := mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞) (I := IT) (U := puncturedTotalSpace C)
      (unitSection C i x)).mdifferentiableAt (by simp))
    ((unitSection_contMDiff C i x).mdifferentiableAt (by simp))
  change mfderiv I IT f x = _ at hd
  change angularCovector A (f x)
    ((mfderiv IT IT (Subtype.val : puncturedTotalSpace C → C.determinantCore.TotalSpace)
      (unitSection C i x)).comp (mfderiv I IT (unitSection C i) x) (v 0)) = _
  rw [← hd]
  refine he.trans ?_
  change ComplexAngularCovector.angularCovector
    (C.determinantCore.localTriv i (f x)).2 0 +
    (-1 / (2 * Real.pi)) * (A.determinantForm i x.val
      (mfderiv I I (Subtype.val : chartBase C i → M) x (v 0))).im = _
  rw [map_zero, zero_add]


variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

theorem localConnectionForm_exterior (i : ι) :
    DifferentialForm.exteriorDerivative (localConnectionForm A g q RA i) =
      DifferentialForm.pullback (Subtype.val : chartBase C i → M) contMDiff_subtype_val
        (ProSuppliedConnectionConsumer.suppliedFirstChernForm g q hm hq A RA) := by
  unfold localConnectionForm
  rw [← DifferentialForm.exteriorDerivative_pullback,
    DeterminantAngularFirstChern4.angularForm_exterior_eq_pullback A g q RA hm hq,
    ← DifferentialForm.pullback_comp]
  have hp : (fun r : puncturedTotalSpace C => r.val.proj) ∘ unitSection C i =
      (Subtype.val : chartBase C i → M) := funext fun x => chartEmbedding_proj C i (x,1)
  congr 1

end IndexTheory.SpinCIndex.DeterminantChartConnection4
