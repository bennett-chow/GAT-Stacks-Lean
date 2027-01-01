import IndexTheory.Index.MetricComplexTwoFormCore4
import IndexTheory.Index.SmoothDPlus4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualTwoFormNativeEvaluation4
open Bundle DifferentialGeometry Filter Set
open MetricComplexTwoForm4 TwoFormRepresentation4 Spin4 Spin4.IntrinsicCurvatureAction4
open Spin4.BundleCliffordCompatibility4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)

theorem actual_evaluation_pullback (x : M) (p : MetricTangentCoframe g x)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) :
    ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm
      (tangentCoordinatesEquiv g x p α)).compContinuousLinearMap
      (p.toContinuousLinearEquiv g).toContinuousLinearMap = α := by
  apply (tangentCoordinatesEquiv g x p).injective
  rw [tangentCoordinatesEquiv_apply]
  ext r
  change ((coordinatesEquiv _).symm (tangentCoordinatesEquiv g x p α))
    ((p.toContinuousLinearEquiv g).toContinuousLinearMap ∘
      ![(p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst r) 1),
        (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1)]) = _
  have he : ((p.toContinuousLinearEquiv g).toContinuousLinearMap ∘
      ![(p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst r) 1),
        (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1)]) =
      ![EuclideanSpace.single (pairFirst r) 1,EuclideanSpace.single (pairSecond r) 1] := by
    funext k
    fin_cases k <;> simp
  rw [he]
  have hh := congrArg (fun z : C6 => z r)
    ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).apply_symm_apply
      (tangentCoordinatesEquiv g x p α))
  simpa only [coordinatesEquiv_apply,coordinates,complexFormCoordinates,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] using hh


/-- Actual real native evaluation of a physical imaginary two-form from its
metric C6 coefficients, retaining the actual coframe-to-native change. -/
def nativeTwoEvaluation (q : ∀ x, MetricTangentCoframe g x)
    (a : M) (U V : R4) (x : M) : C6 →L[ℝ] ℝ :=
  (Complex.imCLM.comp (ContinuousAlternatingMap.apply ℝ R4 ℂ ![U,V])).comp
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (((q x).toContinuousLinearEquiv g).toContinuousLinearMap.comp
        ((trivializationAt R4 (TangentSpace I) a).symmL ℝ x))).comp
      ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm.toContinuousLinearMap.restrictScalars ℝ))

/-- Exact native evaluation in the original tangent fibers, on genuine
metric-frame coordinates of the original alternating form. -/
theorem nativeTwoEvaluation_coordinates
    (q : ∀ x, MetricTangentCoframe g x) (a : M) (U V : R4) (x : M)
    (β : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) :
    nativeTwoEvaluation g q a U V x (tangentCoordinatesEquiv g x (q x) β) =
      (β ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ x U,
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ x V]).im := by
  have h := congrArg (fun B : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ =>
      (B ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ x U,
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ x V]).im)
    (actual_evaluation_pullback g x (q x) β)
  change ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm
    (tangentCoordinatesEquiv g x (q x) β)
      (fun j => ((q x).toContinuousLinearEquiv g)
        ((trivializationAt R4 (TangentSpace I) a).symmL ℝ x (![U,V] j)))).im = _
  have he : (fun j : Fin 2 => ((q x).toContinuousLinearEquiv g)
      ((trivializationAt R4 (TangentSpace I) a).symmL ℝ x (![U,V] j))) =
      ((q x).toContinuousLinearEquiv g) ∘
        ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ x U,
          (trivializationAt R4 (TangentSpace I) a).symmL ℝ x V] := by
    funext j; fin_cases j <;> rfl
  rw [he]
  exact h

/-- The actual native evaluation matrix is smooth on the common genuine
metric coframe and tangent-chart patch. -/
theorem nativeTwoEvaluation_contMDiffAt
    (q : ∀ x, MetricTangentCoframe g x) (S : Set M) (hS : IsOpen S)
    (hq : ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M)) S)
    (a : M) (U V : R4) (x : M) (hx : x ∈ S) (hxa : x ∈ (chartAt H a).source) :
    ContMDiffAt I 𝓘(ℝ,C6 →L[ℝ] ℝ) ∞ (nativeTwoEvaluation g q a U V) x := by
  let e := trivializationAt R4 (TangentSpace I) a
  let T (y : M) : R4 →L[ℝ] R4 :=
    ((q y).toContinuousLinearEquiv g).toContinuousLinearMap.comp (e.symmL ℝ y)
  have hbase : x ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet] using hxa
  have hT : ContMDiffAt I 𝓘(ℝ,R4 →L[ℝ] R4) ∞ T x := by
    apply contMDiffAt_clm_of_pointwise
    intro v
    exact contMDiffAt_metricCoframe_section g q hS hq hx
      ((e.contMDiffOn_symmL_section v).contMDiffAt (e.open_baseSet.mem_nhds hbase))
  have hpull : ContDiff ℝ ∞ (fun L : R4 →L[ℝ] R4 =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
        (R4 [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] (R4 [⋀^Fin 2]→L[ℝ] ℂ))) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_real
      (F₁ := R4) (F₂ := ℂ) (ι := Fin 2)).of_le (by simp)
  apply contMDiffAt_clm_of_pointwise
  intro z
  let R := ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm.toContinuousLinearMap.restrictScalars ℝ)
  let L := Complex.imCLM.comp (ContinuousAlternatingMap.apply ℝ R4 ℂ ![U,V])
  exact L.contDiff.contMDiff.contMDiffAt.comp x
    ((hpull.contMDiff.contMDiffAt.comp x hT).clm_apply (contMDiffAt_const (c := R z)))
end IndexTheory.Index.ActualTwoFormNativeEvaluation4
#print axioms IndexTheory.Index.ActualTwoFormNativeEvaluation4.nativeTwoEvaluation_coordinates
#lint- only unusedArguments simpNF synTaut
