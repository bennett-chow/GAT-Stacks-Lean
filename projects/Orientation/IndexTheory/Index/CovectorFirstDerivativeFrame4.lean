import IndexTheory.Index.CoulombCutoffCommutator4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CovectorFirstDerivativeFrame4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4 DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCovectorSharp4 SmoothRealCodifferential4 CoulombPrincipalSymbol4
  MetricCovectorFiniteFrame4 CoulombCutoffCommutator4
  Spin4 Spin4.VariationWeitzenbock4 Spin4.DiracChartEstimate4
  HermitianSectionChartL2
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- An actual compactly extended original inverse-frame vector. -/
def extendedVector (b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b)) (r : Fin 4) :
    ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _) :=
  ⟨fun x => η x • ((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1),
    (η.contMDiff.contMDiffOn).smul_section_of_tsupport (Q.isOpen_baseSet _) hη
      (Q.contMDiffOn_inverse _ _)⟩

private def realComponent (r : Fin 4) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)
private theorem norm_realComponent_le (r : Fin 4) (z : C4) : ‖realComponent r z‖≤‖z‖ :=
  (Complex.abs_re_le_norm (z r)).trans (PiLp.norm_apply_le z r)

private theorem norm_le_sum_coordinates (z : R4) : ‖z‖≤∑ r,‖z r‖ := by
  have he : z=∑ r,z r • EuclideanSpace.single r (1:ℝ) := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr z).symm
  calc
    _ = ‖∑ r,z r • EuclideanSpace.single r (1:ℝ)‖ := congrArg norm he
    _ ≤ ∑ r,‖z r • EuclideanSpace.single r (1:ℝ)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,PiLp.norm_single,norm_one,mul_one]

variable [I.Boundaryless]
/-- Exact derivative of the actual scalar covector coefficient along any
smooth tangent field, in the literal original defining complex chart. -/
theorem coefficient_action (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4)
    (Y : ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _))
    {x : M} (hx : x ∈ (chartAt H a).source) :
    tangentSectionAction Y (cutoffCoefficient Q b ρ hb α r) x =
      realComponent r (fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α))
        (toEuclidean (extChartAt I a x)) (toEuclidean (chartESectionRepr (I := I) a Y x))) := by
  have hc := (contMDiff_cutoffCoordinates I b ρ.contMDiff hb (Q.fromRealForm α)).mdifferentiableAt
    (by simp) (x := x)
  calc
    _ = mvfderiv I (cutoffCoefficient Q b ρ hb α r) x (Y x) :=
      (mvfderiv_real_eq_mfderiv I _ x (Y x)).symm
    _ = realComponent r (mvfderiv I (cutoffCoordinates I b ρ (Q.fromRealForm α)) x (Y x)) :=
      DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply (realComponent r) hc (Y x)
    _ = _ := congrArg (realComponent r) (mvfderiv_eq_fderiv_pushed a hx hc Y)

/-- The physical norm of the differential of each genuine scalar coefficient
is bounded by original chart first derivatives and fixed inverse-frame data. -/
theorem coefficient_differential_bound (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4)
    {x : M} (hx : x ∈ (chartAt H a).source) (hηx : η x=1) :
    ‖Q.fromRealForm (cutoffDifferential (cutoffCoefficient Q b ρ hb α r).contMDiff) x‖ ≤
      (∑ k : Fin 4, ‖toEuclidean (chartESectionRepr (I := I) a (extendedVector Q b η hη k) x)‖) *
      ∑ k : Fin (Module.finrank ℝ R4),
        ‖fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α))
          (toEuclidean (extChartAt I a x)) (EuclideanSpace.single k 1)‖ := by
  let φ := cutoffCoefficient Q b ρ hb α r
  let p := Q.coframe (Q.indexAt b) x
  let Y (k : Fin 4) := extendedVector Q b η hη k
  let L := fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α)) (toEuclidean (extChartAt I a x))
  rw [← metric_coordinates_norm g Q (cutoffDifferential φ.contMDiff) x p]
  calc
    _ ≤ ∑ k : Fin 4, ‖(covectorCoordinates g x p (cutoffDifferential φ.contMDiff x)) k‖ := norm_le_sum_coordinates _
    _ ≤ ∑ k : Fin 4, ‖toEuclidean (chartESectionRepr (I := I) a (Y k) x)‖ *
        ∑ l : Fin (Module.finrank ℝ R4), ‖L (EuclideanSpace.single l 1)‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hy : Y k x=((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1) := by
        change η x • (((Q.coframe (Q.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single k (1:ℝ))) = _
        rw [hηx,one_smul]
      have he : (covectorCoordinates g x p (cutoffDifferential φ.contMDiff x)) k =
          tangentSectionAction (Y k) φ x := by
        rw [covectorCoordinates_apply]
        change mvfderiv I φ x _ = _
        rw [← hy]
        exact mvfderiv_real_eq_mfderiv I φ x (Y k x)
      rw [he,coefficient_action Q a b ρ hb α r (Y k) hx]
      exact (norm_realComponent_le r _).trans (norm_apply_le_norm_mul_sum_coordinate L _)
    _ = _ := by rw [← Finset.sum_mul]

end IndexTheory.Index.CovectorFirstDerivativeFrame4
#print axioms IndexTheory.Index.CovectorFirstDerivativeFrame4.coefficient_differential_bound
#lint- only unusedArguments simpNF synTaut
