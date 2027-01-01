import IndexTheory.Index.SpinorCurvaturePairing4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PerturbedSpinorEnergy4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open Spin4 Spin4.IntrinsicCurvatureAction4 Spin4.QuadraticDescent4
open Spin4.QuadraticSmoothSection4 Spin4.VariationWeitzenbock4
open Spin4.BundleConnectionLaplacian4 Spin4.DeterminantCurvatureDescent4
open Spin4.ConnectionEnergy4 Spin4.DiracEnergyEstimate4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DeterminantCurvatureVariation4 SmoothDPlus4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The actual perturbed curvature coordinates at the same fixed chart center. -/
theorem curvature_coordinates_center (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (fun p => Spin4.BundleWeitzenbock4.determinantCurvatureInFrame (C := C)
        g (q (C.indexAt x)) (C.indexAt x) x (extChartAt I x x) p +
      Complex.I * (perturbationExteriorDerivativeInFrame g (q (C.indexAt x))
        α x (extChartAt I x x) p : ℂ)) =
    complexFormCoordinates (curvatureForm g q hm hq α x)
      (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1)) := by
  rw [curvatureForm_eq,determinantCurvatureCoordinates_center]
  funext p
  simp only [complexFormCoordinates,ContinuousAlternatingMap.add_apply]
  congr 1
  rw [imaginaryExterior_apply,realExterior_center]
  simp only [perturbationExteriorDerivativeInFrame,chartMetricDirections4,metricChartFrame_center]

/-- Intrinsic positive Weitzenböck identity for the genuine smooth determinant
perturbation on the same dependent spinor fibers. -/
theorem perturbed_square_intrinsic
    (α : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    let A := perturbedGeometricForms g q hm hq α
    bundleDiracMinus A g q (bundleDiracPlus A g q s) x =
      positiveConnectionLaplacian A g s x + ((metricScalarAt g x : ℂ)/4) • s x +
      (1/2 : ℂ) • metricTwoFormPlus g q x (curvatureForm g q hm hq α x) (s x) := by
  have h := perturbedDiracMinusPlus_weitzenbock g q hm hq α s x
  have ht (v : C.positiveCore.Fiber x) :
      (C.positiveCore.localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    C.positiveCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have hs : coreChartCoordinates C.positiveRealCore (C.indexAt x) s x = s x := ht (s x)
  dsimp only at h ⊢
  simp only [ht,hs,curvature_coordinates_center g q hm hq α x] at h
  apply Subtype.ext
  exact h

/-- Actual scalar and perturbed determinant-curvature potential, with the
unchanged scalar one-quarter and determinant one-half factors. -/
def potential (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : C.positiveCore.Fiber x) : C.positiveCore.Fiber x :=
  (metricScalarAt g x / 4 : ℝ) • v +
    (1/2 : ℝ) • metricTwoFormPlus g q x (curvatureForm g q hm hq α x) v

theorem contMDiff_potential (α : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ,positiveSpinors)) ∞
      (fun x => (⟨x,potential g q hm hq α x (s x)⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  have hf := (smoothTwoFormPlus g q hm hq (curvatureSection g q hm hq α) s).contMDiff
  exact ((metricScalar_smooth g).div_const 4).smul_section s.contMDiff |>.add_section
    (contMDiff_const.smul_section hf)

theorem perturbed_square_eq_laplacian_add_potential
    (α : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    let A := perturbedGeometricForms g q hm hq α
    bundleDiracMinus A g q (bundleDiracPlus A g q s) x =
      positiveConnectionLaplacian A g s x + potential g q hm hq α x (s x) := by
  dsimp only
  rw [perturbed_square_intrinsic g q hm hq α s x]
  simp only [potential,Complex.ofReal_div,Complex.ofReal_ofNat,
    ← Complex.coe_smul,Complex.ofReal_one,add_assoc]

section Closed
variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance positiveFiberScalarTower : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)

theorem integrable_potentialPairing
    (α : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    Integrable (fun x => inner ℂ (potential g q hm hq α x (s x)) (s x))
      (riemannianVolumeMeasure I M g) := by
  let p : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber :=
    ⟨fun x => potential g q hm hq α x (s x),contMDiff_potential g q hm hq α s⟩
  exact (GreenSpinor4.contMDiff_inner_sections p s).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem realPart_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := by
  simpa only [Complex.reCLM_apply,Function.comp_apply] using
    (Complex.reCLM.integral_comp_comm hf).symm

/-- Integrated energy for every genuine smooth perturbation, with no
connection-dependent estimate and no supplied Weitzenböck premise. -/
theorem positive_energy_balance
    (α : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    let A := perturbedGeometricForms g q hm hq α
    let R := perturbedGeometricForms_regularity g q hm hq α
    let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
    ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hm R s)‖ ^ 2 =
      (∫ x, (covariantEnergy A.positiveCovariantDerivative g s₀ s₀ x).re
        ∂riemannianVolumeMeasure I M g) +
      ∫ x, (inner ℂ (potential g q hm hq α x (s₀ x)) (s₀ x)).re
        ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let A := perturbedGeometricForms g q hm hq α
  let R := perturbedGeometricForms_regularity g q hm hq α
  let Ds := WeakDirac4.positiveTestOperator A g q hm R s
  let D2s := WeakDirac4.negativeTestOperator A g q hm R Ds
  let μ := riemannianVolumeMeasure I M g
  let s₀ := HermitianSectionL2.toSection I μ s
  let D2s₀ := HermitianSectionL2.toSection I μ D2s
  have hg : inner ℂ (negativeSmoothEmbedding C g Ds) (negativeSmoothEmbedding C g Ds) =
      inner ℂ (positiveSmoothEmbedding C g s) (positiveSmoothEmbedding C g D2s) :=
    VariationGreen4.smoothL2_perturbed_green g q hm hq α s Ds
  obtain ⟨hp,he⟩ := integrable_connectionEnergyPairings A.positiveCovariantDerivative g
    (Spin4.BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g q R) C q R.frame_smooth
    (fun hs ht X => A.positiveCovariantDerivative_metric hs ht X) s₀ s₀
  have hv := integrable_potentialPairing g q hm hq α s₀
  change ‖negativeSmoothEmbedding C g Ds‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),hg,(positiveSmoothEmbedding C g).inner_map_map]
  change (∫ x, inner ℂ (s₀ x) (D2s₀ x) ∂μ).re = _
  have hi : Integrable (fun x => inner ℂ (s₀ x) (D2s₀ x)) μ :=
    HermitianSectionL2.integrable_inner I μ s D2s
  rw [realPart_integral hi]
  calc
    (∫ x, (inner ℂ (s₀ x) (D2s₀ x)).re ∂μ) =
      ∫ x, (inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)).re +
        (inner ℂ (potential g q hm hq α x (s₀ x)) (s₀ x)).re ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change (inner ℂ (s₀ x) (D2s₀ x)).re = _
      have hsym : (inner ℂ (s₀ x) (D2s₀ x)).re =
          (inner ℂ (D2s₀ x) (s₀ x)).re := inner_re_symm (𝕜 := ℂ) (s₀ x) (D2s₀ x)
      rw [hsym]
      change (inner ℂ (bundleDiracMinus A g q (bundleDiracPlus A g q s₀) x) (s₀ x)).re = _
      rw [perturbed_square_eq_laplacian_add_potential g q hm hq α s₀ x,
        inner_add_left,Complex.add_re]
    _ = (∫ x, (inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)).re ∂μ) +
      ∫ x, (inner ℂ (potential g q hm hq α x (s₀ x)) (s₀ x)).re ∂μ := integral_add hp.re hv.re
    _ = _ := by
      congr 1
      exact (realPart_integral hp).symm.trans
        ((congrArg Complex.re (integral_positiveConnectionLaplacian_pairing A g q R s₀ s₀)).trans
          (realPart_integral he))

/-- Nonnegativity of the actual covariant energy removes the entire
connection term, without an a priori coefficient bound. -/
theorem potential_integral_le_dirac_norm_sq
    (α : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    let A := perturbedGeometricForms g q hm hq α
    let R := perturbedGeometricForms_regularity g q hm hq α
    let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
    (∫ x, (inner ℂ (potential g q hm hq α x (s₀ x)) (s₀ x)).re
      ∂riemannianVolumeMeasure I M g) ≤
    ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hm R s)‖ ^ 2 := by
  dsimp only
  rw [positive_energy_balance g q hm hq α s]
  apply le_add_of_nonneg_left
  apply integral_nonneg
  intro x
  dsimp only [Pi.zero_apply]
  rw [covariantEnergy_self _ _ _ _ (q (C.indexAt x) x)]
  simp only [Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Closed
end IndexTheory.Index.PerturbedSpinorEnergy4
#lint- only unusedArguments simpNF synTaut
