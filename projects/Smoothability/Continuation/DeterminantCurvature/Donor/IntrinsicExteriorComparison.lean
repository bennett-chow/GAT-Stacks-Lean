import Continuation.DeterminantCurvature.Donor.ChartCovectors
import Continuation.DeterminantCurvature.Donor.RealExteriorDerivative
import Continuation.DeterminantCurvature.Donor.SmoothExterior

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
namespace IndexTheory.Index.DeterminantCurvatureVariation4
open Bundle Set Filter DifferentialGeometry
open Spin4.VariationWeitzenbock4 Spin4.BundleSquareTransport4 SmoothDPlus4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]

private theorem extDeriv_covector (b : R4 → R4 →L[ℝ] ℝ) (x X Y : R4) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1) (b y))
      x ![X,Y] = realExteriorDerivative b x X Y := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := R4) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  change extDeriv (fun y => L (b y)) x ![X,Y] = _
  change (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (L ∘ b) x)) ![X,Y] = _
  rw [L.comp_fderiv]
  simp only [Nat.reduceAdd, Fin.isValue, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Int.reduceNeg, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
    Matrix.cons_val_zero, Fin.removeNth_zero, Fin.tail_vecCons, Matrix.cons_val_fin_one,
    one_mul, Nat.mod_succ, pow_one, Matrix.cons_val_one, neg_mul, realExteriorDerivative, L]
  change ((fderiv ℝ b x) X) Y + -((fderiv ℝ b x) Y) X = _
  rfl

omit [BoundarylessManifold I M] in
private theorem coordinate_one_pullback
    (α : SmoothRealOneForm (I := I) (M := M)) (a : M) {z : R4}
    (hz : z ∈ (extChartAt I a).target) :
    (trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) a
      ⟨(extChartAt I a).symm z,
        DifferentialForm.ofCotangent (fun x => α x) α.contMDiff ((extChartAt I a).symm z)⟩).2 =
    ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1)
      (inverseChartPullback (fun x => α x) a z) := by
  ext v
  rw [continuousAlternatingMap_trivializationAt_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    DifferentialForm.ofCotangent_apply]
  have hy : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, I.range_eq_univ, mfderivWithin_univ,
    (extChartAt I a).right_inv hz]
  rfl

/-- At its actual chart center, the pinned intrinsic exterior derivative is
the antisymmetrized derivative of the genuine inverse-chart covector. -/
theorem realExterior_center
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    realExterior α x ![X,Y] =
      realExteriorDerivative (inverseChartPullback (fun y => α y) x) (extChartAt I x x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) := by
  have he := realExterior_chart α x x (mem_extChartAt_source x)
  have hg : (fun y : R4 =>
      (trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt I x).symm y,
          DifferentialForm.ofCotangent (fun z => α z) α.contMDiff ((extChartAt I x).symm y)⟩).2)
      =ᶠ[𝓝 (extChartAt I x x)]
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1)
        (inverseChartPullback (fun z => α z) x y)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    exact coordinate_one_pullback α x hy
  rw [hg.extDeriv_eq] at he
  have hv := congrArg (fun L : R4 [⋀^Fin 2]→L[ℝ] ℝ =>
      L ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) X,
        (tangentSpaceModelContinuousLinearEquiv (I := I) x) Y]) he
  rw [extDeriv_covector] at hv
  rw [continuousAlternatingMap_trivializationAt_apply] at hv
  have ht (v : TangentSpace I x) :
      (trivializationAt R4 (TangentSpace I) x).symmL ℝ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) v) = v := by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
    exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v
  have hvectors :
      ((trivializationAt R4 (TangentSpace I) x).symmL ℝ x) ∘
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) X,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) Y] = ![X,Y] := by
    funext i
    fin_cases i <;> exact ht _
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvectors] using hv

end IndexTheory.Index.DeterminantCurvatureVariation4
end
