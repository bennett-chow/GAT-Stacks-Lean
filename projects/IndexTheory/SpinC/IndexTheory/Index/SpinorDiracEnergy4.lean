import IndexTheory.Index.SpinorConnectionEnergy4
import IndexTheory.Index.SpinCIntrinsicCurvatureAction4

noncomputable section
set_option maxHeartbeats 2000000
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.DiracEnergyEstimate4
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open IntrinsicCurvatureAction4 DeterminantCurvatureDescent4
open ConnectionEnergy4 BundleConnectionLaplacian4
local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem opNorm_eq_of_isometric_intertwining
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T S : F →L[ℝ] F) (e : F → F) (he : Function.Surjective e)
    (hn : ∀ v, ‖e v‖ = ‖v‖) (h : ∀ v, e (T v) = S (e v)) : ‖T‖ = ‖S‖ := by
  apply le_antisymm
  · apply T.opNorm_le_bound (norm_nonneg S)
    intro v
    calc
      ‖T v‖ = ‖e (T v)‖ := (hn _).symm
      _ = ‖S (e v)‖ := congrArg norm (h v)
      _ ≤ ‖S‖ * ‖e v‖ := S.le_opNorm _
      _ = ‖S‖ * ‖v‖ := congrArg (‖S‖ * ·) (hn v)
  · apply S.opNorm_le_bound (norm_nonneg T)
    intro v
    obtain ⟨u, rfl⟩ := he v
    rw [← h, hn, hn]
    exact T.le_opNorm u

private theorem realPart_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := by
  simpa only [Complex.reCLM_apply, Function.comp_apply] using
    (Complex.reCLM.integral_comp_comm hf).symm

private theorem inner_re_lower_of_norm_bound
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (z v : F) (K : ℝ) (h : ‖z‖ ≤ K * ‖v‖) :
    -K * ‖v‖ ^ 2 ≤ (inner ℂ z v).re := by
  have hn : ‖inner ℂ z v‖ ≤ K * ‖v‖ ^ 2 := by
    calc
      ‖inner ℂ z v‖ ≤ ‖z‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (K * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg v)
      _ = K * ‖v‖ ^ 2 := by ring
  have ha := Complex.abs_re_le_norm (inner ℂ z v)
  have hb := neg_abs_le (inner ℂ z v).re
  linarith

section Metric
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)
  (hmatch : MatchesMetricCoframes (C := C) g q)

def positiveTwoFormOpNorm (α : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (x : M) : ℝ :=
  ‖positiveTwoFormActionCLM (complexFormCoordinates (α x)
    (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1)))‖

def negativeTwoFormOpNorm (α : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (x : M) : ℝ :=
  ‖negativeTwoFormActionCLM (complexFormCoordinates (α x)
    (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1)))‖

include hmatch in
theorem positiveTwoFormOpNorm_local (α : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    positiveTwoFormOpNorm (C := C) g q α x = ‖positiveTwoFormActionCLM
      (complexFormCoordinates (α x) (fun a => ((q i x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1)))‖ := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  apply opNorm_eq_of_isometric_intertwining _ _ (spinCPositiveEquiv (C.transition (C.indexAt x) i x))
    (spinCPositiveEquiv _).surjective (spinCPositiveEquiv _).norm_map
  intro ψ
  exact positiveTwoFormAction_overlap C q hmatch (C.indexAt x) i x
    ⟨C.mem_baseSet_at x, hx⟩ (α x) ψ

include hmatch in
theorem negativeTwoFormOpNorm_local (α : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    negativeTwoFormOpNorm (C := C) g q α x = ‖negativeTwoFormActionCLM
      (complexFormCoordinates (α x) (fun a => ((q i x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single a 1)))‖ := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  apply opNorm_eq_of_isometric_intertwining _ _ (spinCNegativeEquiv (C.transition (C.indexAt x) i x))
    (spinCNegativeEquiv _).surjective (spinCNegativeEquiv _).norm_map
  intro ψ
  exact negativeTwoFormAction_overlap C q hmatch (C.indexAt x) i x
    ⟨C.mem_baseSet_at x, hx⟩ (α x) ψ

variable (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_positiveTwoFormOpNorm
    (α : ContMDiffSection I (E4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
        ℂ (Bundle.Trivial M ℂ))) :
    Continuous (positiveTwoFormOpNorm (C := C) g q α) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hc := (contMDiffAt_metricTwoFormCoordinates g q hq α i x hx (α.contMDiff x)).continuousAt
  have hn := (positiveTwoFormActionCLM.continuous.continuousAt.comp hc).norm
  apply hn.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact positiveTwoFormOpNorm_local g q hmatch α i y hy

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_negativeTwoFormOpNorm
    (α : ContMDiffSection I (E4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
        ℂ (Bundle.Trivial M ℂ))) :
    Continuous (negativeTwoFormOpNorm (C := C) g q α) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hc := (contMDiffAt_metricTwoFormCoordinates g q hq α i x hx (α.contMDiff x)).continuousAt
  have hn := (negativeTwoFormActionCLM.continuous.continuousAt.comp hc).norm
  apply hn.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact negativeTwoFormOpNorm_local g q hmatch α i y hy

theorem norm_metricTwoFormPlus_le (α : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (x : M) (s : C.positiveCore.Fiber x) :
    ‖metricTwoFormPlus g q x (α x) s‖ ≤ positiveTwoFormOpNorm (C := C) g q α x * ‖s‖ :=
  (positiveTwoFormActionCLM _).le_opNorm s

theorem norm_metricTwoFormMinus_le (α : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (x : M) (s : C.negativeCore.Fiber x) :
    ‖metricTwoFormMinus g q x (α x) s‖ ≤ negativeTwoFormOpNorm (C := C) g q α x * ‖s‖ :=
  (negativeTwoFormActionCLM _).le_opNorm s

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- One real bound for both actual chiral curvature potentials. -/
def geometricPotentialBound (x : M) : ℝ :=
  |metricScalarAt g x| / 4 +
    (positiveTwoFormOpNorm (C := C) g q (determinantCurvatureTwoForm C) x +
      negativeTwoFormOpNorm (C := C) g q (determinantCurvatureTwoForm C) x) / 2

theorem geometricPotentialBound_nonneg (x : M) : 0 ≤ geometricPotentialBound (C := C) g q x := by
  unfold geometricPotentialBound positiveTwoFormOpNorm negativeTwoFormOpNorm
  positivity

include hmatch hq in
theorem continuous_geometricPotentialBound : Continuous (geometricPotentialBound (C := C) g q) := by
  have hp := continuous_positiveTwoFormOpNorm g q hmatch hq (determinantCurvatureSection C)
  have hn := continuous_negativeTwoFormOpNorm g q hmatch hq (determinantCurvatureSection C)
  exact (metricScalar_smooth g).continuous.abs.div_const 4 |>.add ((hp.add hn).div_const 2)

include hmatch hq in
theorem exists_uniform_geometricPotentialBound [CompactSpace M] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, geometricPotentialBound (C := C) g q x ≤ K := by
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_geometricPotentialBound g q hmatch hq)).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x
  exact (hB (mem_range_self x)).trans (le_max_right _ _)

/-- The potential in the actual positive Weitzenbock identity. Real scalar
multiplication keeps its smoothness on the original real-base bundle explicit. -/
def positivePotential (x : M) (s : C.positiveCore.Fiber x) : C.positiveCore.Fiber x :=
  (metricScalarAt g x / 4 : ℝ) • s +
    (1 / 2 : ℝ) • metricTwoFormPlus g q x (determinantCurvatureTwoForm C x) s

def negativePotential (x : M) (s : C.negativeCore.Fiber x) : C.negativeCore.Fiber x :=
  (metricScalarAt g x / 4 : ℝ) • s +
    (1 / 2 : ℝ) • metricTwoFormMinus g q x (determinantCurvatureTwoForm C x) s

theorem norm_positivePotential_le (x : M) (s : C.positiveCore.Fiber x) :
    ‖positivePotential g q x s‖ ≤ geometricPotentialBound (C := C) g q x * ‖s‖ := by
  have hp := norm_metricTwoFormPlus_le g q (determinantCurvatureTwoForm C) x s
  have hn : 0 ≤ negativeTwoFormOpNorm (C := C) g q (determinantCurvatureTwoForm C) x := by
    unfold negativeTwoFormOpNorm
    positivity
  calc
    ‖positivePotential g q x s‖ ≤
        ‖(metricScalarAt g x / 4 : ℝ) • s‖ +
        ‖(1 / 2 : ℝ) • metricTwoFormPlus g q x (determinantCurvatureTwoForm C x) s‖ := norm_add_le _ _
    _ = |metricScalarAt g x| / 4 * ‖s‖ +
        (1 / 2 : ℝ) * ‖metricTwoFormPlus g q x (determinantCurvatureTwoForm C x) s‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div]
      norm_num
    _ ≤ geometricPotentialBound (C := C) g q x * ‖s‖ := by
      dsimp only [geometricPotentialBound]
      nlinarith [norm_nonneg s, mul_nonneg hn (norm_nonneg s)]

theorem norm_negativePotential_le (x : M) (s : C.negativeCore.Fiber x) :
    ‖negativePotential g q x s‖ ≤ geometricPotentialBound (C := C) g q x * ‖s‖ := by
  have hn := norm_metricTwoFormMinus_le g q (determinantCurvatureTwoForm C) x s
  have hp : 0 ≤ positiveTwoFormOpNorm (C := C) g q (determinantCurvatureTwoForm C) x := by
    unfold positiveTwoFormOpNorm
    positivity
  calc
    ‖negativePotential g q x s‖ ≤
        ‖(metricScalarAt g x / 4 : ℝ) • s‖ +
        ‖(1 / 2 : ℝ) • metricTwoFormMinus g q x (determinantCurvatureTwoForm C x) s‖ := norm_add_le _ _
    _ = |metricScalarAt g x| / 4 * ‖s‖ +
        (1 / 2 : ℝ) * ‖metricTwoFormMinus g q x (determinantCurvatureTwoForm C x) s‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div]
      norm_num
    _ ≤ geometricPotentialBound (C := C) g q x * ‖s‖ := by
      dsimp only [geometricPotentialBound]
      nlinarith [norm_nonneg s, mul_nonneg hp (norm_nonneg s)]

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_positivePotential
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun x => (⟨x, positivePotential g q x (s x)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  have hscalar := (metricScalar_smooth g).div_const 4
  have hF := (smoothTwoFormPlus g q hmatch hq (determinantCurvatureSection C) s).contMDiff
  exact (hscalar.smul_section s.contMDiff).add_section (contMDiff_const.smul_section hF)

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_negativePotential
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun x => (⟨x, negativePotential g q x (s x)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  have hscalar := (metricScalar_smooth g).div_const 4
  have hF := (smoothTwoFormMinus g q hmatch hq (determinantCurvatureSection C) s).contMDiff
  exact (hscalar.smul_section s.contMDiff).add_section (contMDiff_const.smul_section hF)

variable [BoundarylessManifold I M]
include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem geometricSquarePlus_eq_laplacian_add_potential
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    bundleDiracMinus A g q (bundleDiracPlus A g q s) x =
      positiveConnectionLaplacian A g s x + positivePotential g q x (s x) := by
  dsimp only
  rw [geometricDiracMinusPlus_intrinsic g q hmatch hq s x]
  simp only [positivePotential, Complex.ofReal_div, Complex.ofReal_ofNat,
    ← Complex.coe_smul, Complex.ofReal_one, add_assoc]

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem geometricSquareMinus_eq_laplacian_add_potential
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    bundleDiracPlus A g q (bundleDiracMinus A g q s) x =
      negativeConnectionLaplacian A g s x + negativePotential g q x (s x) := by
  dsimp only
  rw [geometricDiracPlusMinus_intrinsic g q hmatch hq s x]
  simp only [negativePotential, Complex.ofReal_div, Complex.ofReal_ofNat,
    ← Complex.coe_smul, Complex.ofReal_one, add_assoc]

section Closed
variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance positiveFiberScalarTower : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance negativeFiberScalarTower : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

include hmatch hq in
omit [BoundarylessManifold I M] in
set_option backward.isDefEq.respectTransparency false in
theorem integrable_positivePotentialPairing
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    Integrable (fun x => inner ℂ (positivePotential g q x (s x)) (s x))
      (riemannianVolumeMeasure I M g) := by
  let p : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber :=
    ⟨fun x => positivePotential g q x (s x), contMDiff_positivePotential g q hmatch hq s⟩
  exact (GreenSpinor4.contMDiff_inner_sections p s).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hmatch hq in
omit [BoundarylessManifold I M] in
set_option backward.isDefEq.respectTransparency false in
theorem integrable_negativePotentialPairing
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    Integrable (fun x => inner ℂ (negativePotential g q x (s x)) (s x))
      (riemannianVolumeMeasure I M g) := by
  let p : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber :=
    ⟨fun x => negativePotential g q x (s x), contMDiff_negativePotential g q hmatch hq s⟩
  exact (GreenSpinor4.contMDiff_inner_sections p s).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem positive_dirac_energy_balance (s : PositiveSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
    ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)‖ ^ 2 =
      (∫ x, (covariantEnergy A.positiveCovariantDerivative g s₀ s₀ x).re
        ∂riemannianVolumeMeasure I M g) +
      ∫ x, (inner ℂ (positivePotential g q x (s₀ x)) (s₀ x)).re
        ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
  let Ds := WeakDirac4.positiveTestOperator A g q hmatch R s
  let D2s := WeakDirac4.negativeTestOperator A g q hmatch R Ds
  let μ := riemannianVolumeMeasure I M g
  let s₀ := HermitianSectionL2.toSection I μ s
  let D2s₀ := HermitianSectionL2.toSection I μ D2s
  have hg : inner ℂ (negativeSmoothEmbedding C g Ds) (negativeSmoothEmbedding C g Ds) =
      inner ℂ (positiveSmoothEmbedding C g s) (positiveSmoothEmbedding C g D2s) :=
    DiracGreen4.smoothL2_green g q hmatch hq s Ds
  obtain ⟨hp, he⟩ := integrable_connectionEnergyPairings A.positiveCovariantDerivative g
    (BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g q R) C q R.frame_smooth
    (fun hs ht X => A.positiveCovariantDerivative_metric hs ht X) s₀ s₀
  have hv := integrable_positivePotentialPairing g q hmatch hq s₀
  change ‖negativeSmoothEmbedding C g Ds‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, (positiveSmoothEmbedding C g).inner_map_map]
  change (∫ x, inner ℂ (s₀ x) (D2s₀ x) ∂μ).re = _
  have hi : Integrable (fun x => inner ℂ (s₀ x) (D2s₀ x)) μ :=
    HermitianSectionL2.integrable_inner I μ s D2s
  rw [realPart_integral hi]
  calc
    (∫ x, (inner ℂ (s₀ x) (D2s₀ x)).re ∂μ) =
        ∫ x, (inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)).re +
          (inner ℂ (positivePotential g q x (s₀ x)) (s₀ x)).re ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change (inner ℂ (s₀ x) (D2s₀ x)).re =
        (inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)).re +
          (inner ℂ (positivePotential g q x (s₀ x)) (s₀ x)).re
      have hsym : (inner ℂ (s₀ x) (D2s₀ x)).re = (inner ℂ (D2s₀ x) (s₀ x)).re :=
        inner_re_symm (𝕜 := ℂ) (s₀ x) (D2s₀ x)
      rw [hsym]
      change (inner ℂ (bundleDiracMinus A g q (bundleDiracPlus A g q s₀) x) (s₀ x)).re = _
      rw [geometricSquarePlus_eq_laplacian_add_potential g q hmatch hq s₀ x,
        inner_add_left, Complex.add_re]
    _ = (∫ x, (inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)).re ∂μ) +
        ∫ x, (inner ℂ (positivePotential g q x (s₀ x)) (s₀ x)).re ∂μ := integral_add hp.re hv.re
    _ = _ := by
      congr 1
      change (∫ x, (inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)).re ∂μ) =
        ∫ x, (covariantEnergy A.positiveCovariantDerivative g s₀ s₀ x).re ∂μ
      have hplap : Integrable (fun x => inner ℂ (positiveConnectionLaplacian A g s₀ x) (s₀ x)) μ := hp
      exact (realPart_integral hplap).symm.trans
        ((congrArg Complex.re (integral_positiveConnectionLaplacian_pairing A g q R s₀ s₀)).trans
          (realPart_integral he))

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem negative_dirac_energy_balance (s : NegativeSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
    ‖positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R s)‖ ^ 2 =
      (∫ x, (covariantEnergy A.negativeCovariantDerivative g s₀ s₀ x).re
        ∂riemannianVolumeMeasure I M g) +
      ∫ x, (inner ℂ (negativePotential g q x (s₀ x)) (s₀ x)).re
        ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
  let Ds := WeakDirac4.negativeTestOperator A g q hmatch R s
  let D2s := WeakDirac4.positiveTestOperator A g q hmatch R Ds
  let μ := riemannianVolumeMeasure I M g
  let s₀ := HermitianSectionL2.toSection I μ s
  let D2s₀ := HermitianSectionL2.toSection I μ D2s
  have hg : inner ℂ (positiveSmoothEmbedding C g Ds) (positiveSmoothEmbedding C g Ds) =
      inner ℂ (negativeSmoothEmbedding C g D2s) (negativeSmoothEmbedding C g s) :=
    (DiracGreen4.smoothL2_green g q hmatch hq Ds s).symm
  obtain ⟨hp, he⟩ := integrable_connectionEnergyPairings A.negativeCovariantDerivative g
    (BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g q R) C q R.frame_smooth
    (fun hs ht X => A.negativeCovariantDerivative_metric hs ht X) s₀ s₀
  have hv := integrable_negativePotentialPairing g q hmatch hq s₀
  change ‖positiveSmoothEmbedding C g Ds‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, (negativeSmoothEmbedding C g).inner_map_map]
  change (∫ x, inner ℂ (D2s₀ x) (s₀ x) ∂μ).re = _
  have hi : Integrable (fun x => inner ℂ (D2s₀ x) (s₀ x)) μ :=
    HermitianSectionL2.integrable_inner I μ D2s s
  rw [realPart_integral hi]
  calc
    (∫ x, (inner ℂ (D2s₀ x) (s₀ x)).re ∂μ) =
        ∫ x, (inner ℂ (negativeConnectionLaplacian A g s₀ x) (s₀ x)).re +
          (inner ℂ (negativePotential g q x (s₀ x)) (s₀ x)).re ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change (inner ℂ (bundleDiracPlus A g q (bundleDiracMinus A g q s₀) x) (s₀ x)).re = _
      rw [geometricSquareMinus_eq_laplacian_add_potential g q hmatch hq s₀ x,
        inner_add_left, Complex.add_re]
    _ = (∫ x, (inner ℂ (negativeConnectionLaplacian A g s₀ x) (s₀ x)).re ∂μ) +
        ∫ x, (inner ℂ (negativePotential g q x (s₀ x)) (s₀ x)).re ∂μ := integral_add hp.re hv.re
    _ = _ := by
      congr 1
      change (∫ x, (inner ℂ (negativeConnectionLaplacian A g s₀ x) (s₀ x)).re ∂μ) =
        ∫ x, (covariantEnergy A.negativeCovariantDerivative g s₀ s₀ x).re ∂μ
      have hplap : Integrable (fun x => inner ℂ (negativeConnectionLaplacian A g s₀ x) (s₀ x)) μ := hp
      exact (realPart_integral hplap).symm.trans
        ((congrArg Complex.re (integral_negativeConnectionLaplacian_pairing A g q R s₀ s₀)).trans
          (realPart_integral he))

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem positive_covariant_energy_le_of_bound (K : ℝ)
    (hK : ∀ x, geometricPotentialBound (C := C) g q x ≤ K) (s : PositiveSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
    (∫ x, (covariantEnergy A.positiveCovariantDerivative g s₀ s₀ x).re
      ∂riemannianVolumeMeasure I M g) ≤
      ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)‖ ^ 2 +
        K * ‖positiveSmoothEmbedding C g s‖ ^ 2 := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let s₀ := HermitianSectionL2.toSection I μ s
  have hn : Integrable (fun x => ‖s₀ x‖ ^ 2) μ := by
    apply (HermitianSectionL2.integrable_inner I μ s s).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hv := integrable_positivePotentialPairing g q hmatch hq s₀
  have hlower : (∫ x, -K * ‖s₀ x‖ ^ 2 ∂μ) ≤
      ∫ x, (inner ℂ (positivePotential g q x (s₀ x)) (s₀ x)).re ∂μ := by
    apply integral_mono (hn.const_mul (-K)) hv.re
    intro x
    apply inner_re_lower_of_norm_bound
    exact (norm_positivePotential_le g q x (s₀ x)).trans
      (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))
  have hnorm : (∫ x, ‖s₀ x‖ ^ 2 ∂μ) = ‖positiveSmoothEmbedding C g s‖ ^ 2 :=
    (HermitianSectionL2.norm_smoothEmbedding_sq I μ s).symm
  rw [integral_const_mul, hnorm] at hlower
  have he := positive_dirac_energy_balance g q hmatch hq s
  dsimp only at he
  linarith

include hmatch hq in
set_option backward.isDefEq.respectTransparency false in
theorem negative_covariant_energy_le_of_bound (K : ℝ)
    (hK : ∀ x, geometricPotentialBound (C := C) g q x ≤ K) (s : NegativeSmoothL2 C g) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
    (∫ x, (covariantEnergy A.negativeCovariantDerivative g s₀ s₀ x).re
      ∂riemannianVolumeMeasure I M g) ≤
      ‖positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R s)‖ ^ 2 +
        K * ‖negativeSmoothEmbedding C g s‖ ^ 2 := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let s₀ := HermitianSectionL2.toSection I μ s
  have hn : Integrable (fun x => ‖s₀ x‖ ^ 2) μ := by
    apply (HermitianSectionL2.integrable_inner I μ s s).re.congr
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq _
  have hv := integrable_negativePotentialPairing g q hmatch hq s₀
  have hlower : (∫ x, -K * ‖s₀ x‖ ^ 2 ∂μ) ≤
      ∫ x, (inner ℂ (negativePotential g q x (s₀ x)) (s₀ x)).re ∂μ := by
    apply integral_mono (hn.const_mul (-K)) hv.re
    intro x
    apply inner_re_lower_of_norm_bound
    exact (norm_negativePotential_le g q x (s₀ x)).trans
      (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))
  have hnorm : (∫ x, ‖s₀ x‖ ^ 2 ∂μ) = ‖negativeSmoothEmbedding C g s‖ ^ 2 :=
    (HermitianSectionL2.norm_smoothEmbedding_sq I μ s).symm
  rw [integral_const_mul, hnorm] at hlower
  have he := negative_dirac_energy_balance g q hmatch hq s
  dsimp only at he
  linarith

include hmatch hq in
/-- A single geometry-dependent nonnegative constant works for every smooth
section of BOTH original chiral bundles. The curvature bound is produced by
compactness of the actual smooth metric and determinant curvature action. -/
theorem exists_geometric_dirac_energy_bound :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let R := BundleDiracComposition4.geometricForms_regularity g q hmatch hq
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ s : PositiveSmoothL2 C g,
        let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
        (∫ x, (covariantEnergy A.positiveCovariantDerivative g s₀ s₀ x).re
          ∂riemannianVolumeMeasure I M g) ≤
          ‖negativeSmoothEmbedding C g (WeakDirac4.positiveTestOperator A g q hmatch R s)‖ ^ 2 +
            K * ‖positiveSmoothEmbedding C g s‖ ^ 2) ∧
      (∀ s : NegativeSmoothL2 C g,
        let s₀ := HermitianSectionL2.toSection I (riemannianVolumeMeasure I M g) s
        (∫ x, (covariantEnergy A.negativeCovariantDerivative g s₀ s₀ x).re
          ∂riemannianVolumeMeasure I M g) ≤
          ‖positiveSmoothEmbedding C g (WeakDirac4.negativeTestOperator A g q hmatch R s)‖ ^ 2 +
            K * ‖negativeSmoothEmbedding C g s‖ ^ 2) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_geometricPotentialBound g q hmatch hq
  exact ⟨K, hK, positive_covariant_energy_le_of_bound g q hmatch hq K hbound,
    negative_covariant_energy_le_of_bound g q hmatch hq K hbound⟩

end Closed
end Metric
end IndexTheory.Index.Spin4.DiracEnergyEstimate4
