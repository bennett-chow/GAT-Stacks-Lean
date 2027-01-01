import IndexTheory.Index.PerturbedSpinorEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothSWSpinorCoercivity4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open Spin4 Spin4.IntrinsicCurvatureAction4 Spin4.QuadraticDescent4
open Spin4.QuadraticSmoothSection4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DeterminantCurvatureVariation4 SmoothDPlus4
open PerturbedSpinorEnergy4 SpinorCurvaturePairing4 HermitianSectionL2
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
private theorem real_potential_pairing (v w : positiveSpinors) (r : ℝ) :
    (inner ℂ (r • v + (1/2 : ℝ) • w) v).re =
      r*‖v‖^2 + (1/2 : ℝ)*(inner ℂ w v).re := by
  simp [← Complex.coe_smul,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow,mul_comm]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance positiveFiberScalarTower : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The existing quadratic section is its original fiber quadratic in the
selected bundle coordinates; no new quadratic is chosen. -/
theorem quadratic_apply
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    quadratic C g q hm hq s x = WithLp.toLp 2 (swQuadratic (s x)) := by
  rw [← polarized_diagonal C g q hm hq s,polarized_apply]
  change QuadraticPolarization4.polarization (s x) (s x) = WithLp.toLp 2 (swQuadratic (s x))
  ext p
  exact QuadraticPolarization4.polarization_diagonal (s x) p

/-- Pointwise residual control on the genuine original spinor bundle. -/
theorem pointwise_residual_bound
    (α : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (S : ℝ) (hS : ∀ x, -S ≤ metricScalarAt g x / 4) (x : M) :
    ‖s x‖ ^ 2 ≤
      2 * (inner ℂ (potential g q hm hq α x (s x)) (s x)).re +
      (2*S+1)^2 + 2 * ‖(show C6 from quadratic C g q hm hq s x) -
        (show C6 from positiveCurvature g q hm hq α x)‖ ^ 2 := by
  have h := positive_residual_coercivity
    (show C6 from curvatureC6 g q hm hq α x) (s x)
    (metricScalarAt g x / 4) S (hS x)
  have hz : (curvatureC6 g q hm hq α x).ofLp =
      complexFormCoordinates (curvatureForm g q hm hq α x)
        (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single a 1)) := by
    change (tangentCoordinatesEquiv g x (q (C.indexAt x) x)
      (curvatureForm g q hm hq α x)).ofLp = _
    rw [tangentCoordinatesEquiv_apply]
    rfl
  rw [quadratic_apply]
  change ‖s x‖ ^ 2 ≤ 2 * _ + (2*S+1)^2 +
    2 * ‖WithLp.toLp 2 (swQuadratic (s x)) - projection (curvatureC6 g q hm hq α x)‖ ^ 2
  have hp : (inner ℂ (potential g q hm hq α x (s x)) (s x)).re =
      (metricScalarAt g x/4) * ‖s x‖^2 + (1/2 : ℝ) *
        (inner ℂ (positiveTwoFormActionCLM (curvatureC6 g q hm hq α x).ofLp (s x)) (s x)).re := by
    rw [hz]
    exact real_potential_pairing (s x)
      (metricTwoFormPlus g q x (curvatureForm g q hm hq α x) (s x)) (metricScalarAt g x / 4)
  rw [hp]
  exact h

section Closed
variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed smooth SW curvature residual in the SAME original C6 bundle. -/
def curvatureResidual (α : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g) :=
  quadratic C g q hm hq s - positiveCurvature g q hm hq α

/-- A priori estimate for arbitrary genuine smooth coefficients and spinors.
The coefficient occurs only through the actual Dirac/curvature residuals.
The fixed scalar bound and physical metric volume are the only constants. -/
theorem smooth_residual_bound
    (S : ℝ) (hS : ∀ x, -S ≤ metricScalarAt g x / 4)
    (α : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    let A := perturbedGeometricForms g q hm hq α
    let R := perturbedGeometricForms_regularity g q hm hq α
    ‖positiveSmoothEmbedding C g s‖ ^ 2 ≤
      2 * ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hm R s)‖ ^ 2 +
      (2*S+1)^2 * (riemannianVolumeMeasure I M g).real univ +
      2 * ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (curvatureResidual g q hm hq α s)‖ ^ 2 := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let s₀ := toSection I μ s
  let r := curvatureResidual g q hm hq α s
  have hi : Integrable (fun x => ‖s₀ x‖ ^ 2) μ := by
    apply (integrable_inner I μ s s).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hr : Integrable (fun x => ‖toSection I μ r x‖ ^ 2) μ := by
    apply (integrable_inner I μ r r).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hp : Integrable (fun x =>
      (inner ℂ (potential g q hm hq α x (s₀ x)) (s₀ x)).re) μ :=
    (integrable_potentialPairing g q hm hq α s₀).re
  have hc : Integrable (fun _ : M => (2*S+1)^2) μ := integrable_const _
  have hb : (∫ x, ‖s₀ x‖^2 ∂μ) ≤
      ∫ x, 2*(inner ℂ (potential g q hm hq α x (s₀ x)) (s₀ x)).re +
        (2*S+1)^2 + 2*‖toSection I μ r x‖^2 ∂μ := by
    apply integral_mono hi (((hp.const_mul 2).add hc).add (hr.const_mul 2))
    intro x
    exact pointwise_residual_bound g q hm hq α s₀ S hS x
  have hadd := integral_add ((hp.const_mul 2).add hc) (hr.const_mul 2)
  dsimp only [Pi.add_apply] at hadd
  rw [hadd] at hb
  have hadd2 := integral_add (hp.const_mul 2) hc
  rw [hadd2,integral_const_mul,integral_const_mul,integral_const,smul_eq_mul] at hb
  have hn := norm_smoothEmbedding_sq I μ s
  have hrn := norm_smoothEmbedding_sq I μ r
  change ‖positiveSmoothEmbedding C g s‖ ^ 2 = _ at hn
  rw [← hn,← hrn] at hb
  have he := potential_integral_le_dirac_norm_sq g q hm hq α s
  dsimp only at he
  dsimp only [μ,r] at hb
  nlinarith

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Compactness of the metric base supplies one scalar lower bound for every
coefficient and every spinor; no solution bound is an input. -/
theorem exists_scalar_lower_bound : ∃ S : ℝ, 0 ≤ S ∧ ∀ x, -S ≤ metricScalarAt g x / 4 := by
  obtain ⟨B,hB⟩ := (isCompact_range (metricScalar_smooth g).continuous.abs).bddAbove
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  have hb := (hB (mem_range_self x)).trans (le_max_right 0 B)
  have hs := neg_abs_le (metricScalarAt g x)
  have hn : 0 ≤ max 0 B := le_max_left _ _
  linarith

end Closed
end IndexTheory.Index.SmoothSWSpinorCoercivity4
#lint- only unusedArguments simpNF synTaut
