import IndexTheory.Index.SpinCBundleConnectionSmooth4
import IndexTheory.Index.SpinorL2Space4
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual complex and spinor covariant integration by parts

The pinned scalar divergence theorem gives complex directional integration by
parts, using the same Riemannian volume and compact support of the actual
smooth tangent field. Unitary smooth bundle charts give smoothness of the
actual Hermitian section pairing. The already-proved compatibility of the
actual chiral covariant derivatives therefore yields global covariant pairing
identities. On closed four-manifolds their separate terms are integrable,
by the proved smoothness of the original covariant derivatives, and the
individual directional integration-by-parts formulas follow.

No formal-adjoint hypothesis, Green identity, normal frame or alternative
section carrier is supplied. This is a directional covariant derivative
result; the Clifford-current cancellation needed for the Dirac Green
identity is a separate obligation.
-/

noncomputable section
namespace IndexTheory.Index.Spin4.GreenSpinor4
open Bundle MeasureTheory Filter Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

section Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_complex_clm (L : ℂ →L[ℝ] ℝ) {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  change mvfderiv I (L ∘ f) x X = _
  rw [mvfderiv_comp_apply x L.mdifferentiableAt hf X]
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) L (f x)) (mvfderiv I f x X) = _
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

variable [Module.Finite ℝ E] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
/-- The actual complex directional derivative is determined by its real and
imaginary scalar derivatives in the same tangent vector. -/
theorem complexAction_decompose (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (x : M) :
    mvfderiv I f x (X x) =
      (tangentSectionAction X (fun y => (f y).re) x : ℂ) +
        Complex.I * (tangentSectionAction X (fun y => (f y).im) x : ℂ) := by
  have hr := mvfderiv_complex_clm Complex.reCLM (hf.mdifferentiableAt (by simp)) (X x)
  have hi := mvfderiv_complex_clm Complex.imCLM (hf.mdifferentiableAt (by simp)) (X x)
  have hr' : tangentSectionAction X (fun y => (f y).re) x =
      (mvfderiv I f x (X x)).re := by
    exact hr
  have hi' : tangentSectionAction X (fun y => (f y).im) x =
      (mvfderiv I f x (X x)).im := by
    exact hi
  rw [hr', hi']
  simpa only [mul_comm] using (Complex.re_add_im (mvfderiv I f x (X x))).symm

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Complex integration by parts for the actual directional derivative and
pinned Riemannian volume, with compact support only on the tangent field. -/
theorem integral_complexAction_eq_neg_divergence
    (g : SmoothRiemannianMetric I M) {f : M → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : HasCompactSupport X) :
    (∫ x, mvfderiv I f x (X x) ∂riemannianVolumeMeasure I M g) =
      -(∫ x, f x * (divergenceG g X x : ℂ) ∂riemannianVolumeMeasure I M g) := by
  have hfr : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (f x).re) :=
    Complex.reCLM.contMDiff.comp hf
  have hfi : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (f x).im) :=
    Complex.imCLM.contMDiff.comp hf
  have hri := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (tangentSectionAction_contMDiff X hfr).continuous
    (hasCompactSupport_tangentSectionAction hX (fun x => (f x).re))
  have hii := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (tangentSectionAction_contMDiff X hfi).continuous
    (hasCompactSupport_tangentSectionAction hX (fun x => (f x).im))
  have hrd := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (hfr.continuous.mul (divergence_g_contMDiff g X).continuous)
    (hasCompactSupport_divergence_g g hX).mul_left
  have hid := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (hfi.continuous.mul (divergence_g_contMDiff g X).continuous)
    (hasCompactSupport_divergence_g g hX).mul_left
  have hprod : (fun x => f x * (divergenceG g X x : ℂ)) = fun x =>
      ((f x).re * divergenceG g X x : ℝ) +
        Complex.I * ((f x).im * divergenceG g X x : ℝ) := by
    funext x
    apply Complex.ext <;> simp
  rw [funext (complexAction_decompose X hf), integral_add hri.ofReal (hii.ofReal.const_mul _),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_tangentSectionAction_eq_neg_integral_smul_divergence g hfr X hX,
    integral_tangentSectionAction_eq_neg_integral_smul_divergence g hfi X hX,
    hprod, integral_add hrd.ofReal (hid.ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]
  push_cast
  ring

end Scalar
section Pairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V]

omit [IsScalarTower ℝ ℂ F] in
/-- Smoothness of the actual fiberwise Hermitian product is derived in the
unitary smooth bundle charts, without a supplied smooth-inner hypothesis. -/
theorem contMDiff_inner_sections (s t : ContMDiffSection I F ∞ V) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => inner ℂ (s x) (t x)) := by
  intro x
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hs := (e.contMDiffAt_section_iff hx).mp s.contMDiff.contMDiffAt
  have ht := (e.contMDiffAt_section_iff hx).mp t.contMDiff.contMDiffAt
  have hi := (contDiff_inner (𝕜 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp x
    (hs.prodMk_space ht)
  apply hi.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (HermitianSectionL2.UnitaryAtlas.inner_trivializationAt x y hy (s y) (t y)).symm

end Pairing

section Chiral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual global integration by parts for the positive covariant pairing.
The metric compatibility identity is proved for this connection, not assumed. -/
theorem integral_positiveCovariantDerivative_pairing
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : HasCompactSupport X) :
    (∫ x, (inner ℂ (A.positiveCovariantDerivative s x (X x)) (t x) +
      inner ℂ (s x) (A.positiveCovariantDerivative t x (X x)))
        ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner ℂ (s x) (t x) * (divergenceG g X x : ℂ)
        ∂riemannianVolumeMeasure I M g) := by
  have h := integral_complexAction_eq_neg_divergence g (contMDiff_inner_sections s t) X hX
  convert h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (A.positiveCovariantDerivative_metric s.mdifferentiableAt t.mdifferentiableAt (X x)).symm

/-- The same genuine covariant-pairing integration by parts on negative spinors. -/
theorem integral_negativeCovariantDerivative_pairing
    (s t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hX : HasCompactSupport X) :
    (∫ x, (inner ℂ (A.negativeCovariantDerivative s x (X x)) (t x) +
      inner ℂ (s x) (A.negativeCovariantDerivative t x (X x)))
        ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner ℂ (s x) (t x) * (divergenceG g X x : ℂ)
        ∂riemannianVolumeMeasure I M g) := by
  have h := integral_complexAction_eq_neg_divergence g (contMDiff_inner_sections s t) X hX
  convert h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (A.negativeCovariantDerivative_metric s.mdifferentiableAt t.mdifferentiableAt (X x)).symm

end Chiral

section ClosedFour
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def positiveDirectionalSection
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (X : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _)) :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber :=
  ⟨fun x => A.positiveCovariantDerivative s x (X x),
    (BundleConnectionSmooth4.contMDiff_positiveCovariantDerivative A g q R s.contMDiff).clm_bundle_apply
      X.contMDiff⟩

private def negativeDirectionalSection
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (X : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _)) :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber :=
  ⟨fun x => A.negativeCovariantDerivative s x (X x),
    (BundleConnectionSmooth4.contMDiff_negativeCovariantDerivative A g q R s.contMDiff).clm_bundle_apply
      X.contMDiff⟩

include q R

/-- Each positive covariant pairing term is genuinely integrable for the
actual smooth connection; no split of a merely total Bochner integral is used. -/
theorem integrable_positiveCovariantDerivative_pairings
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (X : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _)) :
    Integrable (fun x => inner ℂ (A.positiveCovariantDerivative s x (X x)) (t x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => inner ℂ (s x) (A.positiveCovariantDerivative t x (X x)))
      (riemannianVolumeMeasure I M g) := by
  constructor
  · exact (contMDiff_inner_sections (positiveDirectionalSection A g q R s X) t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (contMDiff_inner_sections s (positiveDirectionalSection A g q R t X)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Genuine separate integrability for the opposite chiral covariant pairings. -/
theorem integrable_negativeCovariantDerivative_pairings
    (s t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (X : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _)) :
    Integrable (fun x => inner ℂ (A.negativeCovariantDerivative s x (X x)) (t x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => inner ℂ (s x) (A.negativeCovariantDerivative t x (X x)))
      (riemannianVolumeMeasure I M g) := by
  constructor
  · exact (contMDiff_inner_sections (negativeDirectionalSection A g q R s X) t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (contMDiff_inner_sections s (negativeDirectionalSection A g q R t X)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Proved directional integration by parts for the actual positive connection. -/
theorem integral_positiveCovariantDerivative_eq_neg
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (X : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _)) :
    (∫ x, inner ℂ (A.positiveCovariantDerivative s x (X x)) (t x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner ℂ (s x) (A.positiveCovariantDerivative t x (X x))
        ∂riemannianVolumeMeasure I M g) -
      (∫ x, inner ℂ (s x) (t x) * (divergenceG g X x : ℂ)
        ∂riemannianVolumeMeasure I M g) := by
  have h := integral_positiveCovariantDerivative_pairing A g s t X
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨h1, h2⟩ := integrable_positiveCovariantDerivative_pairings A g q R s t X
  rw [integral_add h1 h2] at h
  linear_combination h

/-- Proved directional integration by parts for the actual negative connection. -/
theorem integral_negativeCovariantDerivative_eq_neg
    (s t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (X : ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _)) :
    (∫ x, inner ℂ (A.negativeCovariantDerivative s x (X x)) (t x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner ℂ (s x) (A.negativeCovariantDerivative t x (X x))
        ∂riemannianVolumeMeasure I M g) -
      (∫ x, inner ℂ (s x) (t x) * (divergenceG g X x : ℂ)
        ∂riemannianVolumeMeasure I M g) := by
  have h := integral_negativeCovariantDerivative_pairing A g s t X
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨h1, h2⟩ := integrable_negativeCovariantDerivative_pairings A g q R s t X
  rw [integral_add h1 h2] at h
  linear_combination h

end ClosedFour

end IndexTheory.Index.Spin4.GreenSpinor4
