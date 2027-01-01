import Continuation.SignatureChartProbe.Equation
import Continuation.SignatureFirstOrderGreen.NativeIntegration
import Continuation.SignatureSecondOrderGreen.CurrentDerivative

/-! Product decomposition of the transposed scalar chart equation for the native rough resolvent. -/

noncomputable section
open Bundle Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Distributions

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness of the original trace-of-Levi-Civita scalar Laplacian. -/
theorem contMDiff_laplacian_LeviCivita (g : SmoothRiemannianMetric I M)
    {κ : M → ℝ} (hκ : ContMDiff I 𝓘(ℝ) ∞ κ) :
    ContMDiff I 𝓘(ℝ) ∞ (laplacian (LeviCivita g) g κ) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hX := gradientFun_smooth g hκ
  have he : laplacian (LeviCivita g) g κ = TauCeti.Manifold.divergence I (gradientFun g κ) := by
    funext x
    change LinearMap.trace ℝ (TangentSpace I x) ((LeviCivita g) (gradientFun g κ) x).toLinearMap = _
    rw [LeviCivita_eq_current_on_differentiable g _ x (hX.mdifferentiableAt (by simp))]
    rfl
  rw [he]
  exact TauCeti.Manifold.contMDiff_divergence (I := I) (n := ∞) (m := ∞) (k := ∞)
    (by simp) (by simp) (by simpa using hX)

/-- The native scalar Laplacian of a smooth test vanishes off its original closed support. -/
theorem tsupport_laplacian_LeviCivita_subset (g : SmoothRiemannianMetric I M)
    {κ : M → ℝ} (hκ : ContMDiff I 𝓘(ℝ) ∞ κ) :
    tsupport (laplacian (LeviCivita g) g κ) ⊆ tsupport κ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have hgrad (y : M) (hy : y ∉ tsupport κ) : gradientFun g κ y = 0 := by
    have he : κ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
    have hd : mvfderiv I κ y = mvfderiv I (fun _ => (0 : ℝ)) y := by
      unfold mvfderiv
      rw [he.mfderiv_eq, he.self_of_nhds]
      rfl
    simp only [gradientFun_eq, metricSharp_eq, hd, mvfderiv_const]
    exact (metricFlatEquiv g y).symm.map_zero
  have hnear : ∀ᶠ y in 𝓝 x, gradientFun g κ y = (0 : ∀ z, TangentSpace I z) y := by
    filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds h] with y hy
    exact hgrad y hy
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((gradientFun_smooth g hκ).mdifferentiableAt (by simp))
    (mdifferentiableAt_zeroSection ..) Filter.univ_mem hnear
  apply hx
  change LinearMap.trace ℝ (TangentSpace I x) ((LeviCivita g) (gradientFun g κ) x).toLinearMap = 0
  have hz : (LeviCivita g) (fun y => (0 : TangentSpace I y)) x = 0 :=
    (LeviCivita g).isCovariantDerivativeOnUniv.zero (mem_univ x)
  rw [hc, hz]
  exact map_zero _

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- The original covariant derivative of a smooth ordered tensor along a smooth vector field. -/
def metricCovariantAlong (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M))
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    Tensor0SField ∞ k (I := I) (M := M) :=
  { toFun x := (LeviCivita g).multilinear k (fun y => B y) x (X x)
    contMDiff_toFun := by
      let D := metricNabla0S g B
      have he : (fun x => Bundle.continuousMultilinearMap.curryLeftEquiv
          (𝕜 := ℝ) (F := E) (E := TangentSpace I) k x (D x)) =
          (fun x => (LeviCivita g).multilinear k (fun z => B z) x) := by
        funext x
        ext v tail
        exact totalNabla0SFun_apply_eq_multilinear k (LeviCivita g) B x v tail
      have hD := D.contMDiff.multilinear_bundle_curry_left
      have h : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel k ℝ E)) ∞
          (fun x => TotalSpace.mk' (E →L[ℝ] Tensor0SModel k ℝ E) x
            ((LeviCivita g).multilinear k (fun y => B y) x)) := by
        change ContMDiff I _ ∞ (fun x => TotalSpace.mk' _ x
          ((fun y => (LeviCivita g).multilinear k (fun z => B z) y) x))
        rw [← he]
        exact hD
      exact h.clm_bundle_apply X.contMDiff }

/-- The three product-rule summands as an identity of genuine smooth native tensor fields. -/
theorem roughLap0SField_smul_gradient (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ) :
    roughLap0SField g (tensor0SFieldSmulByFun ∞ κ hκ B) =
      tensor0SFieldSmulByFun ∞ (laplacian (LeviCivita g) g κ)
        (contMDiff_laplacian_LeviCivita g hκ) B +
      (2 : ℝ) • metricCovariantAlong g B ⟨gradientFun g κ, gradientFun_smooth g hκ⟩ +
      tensor0SFieldSmulByFun ∞ κ hκ (roughLap0SField g B) := by
  apply ContMDiffSection.ext
  intro x
  ext tail
  have h := Analysis.Parabolic.TensorSpectral.roughScalarTestForcing_apply g κ hκ B x tail
  change κ x * B x tail - roughLap0SField g (tensor0SFieldSmulByFun ∞ κ hκ B) x tail = _ at h
  change roughLap0SField g (tensor0SFieldSmulByFun ∞ κ hκ B) x tail =
    laplacian (LeviCivita g) g κ x * B x tail +
      2 * (((LeviCivita g).multilinear k (fun y => B y) x (gradientFun g κ x)) tail) +
      κ x * roughLap0SField g B x tail
  linarith only [h]

end DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- The shifted resolvent tested on a chart-supported scalar splits into its scalar Laplacian,
mixed covariant derivative, and tensor Laplacian terms with the original metric density. -/
theorem tensorResolventL2_scalar_test_decomposition (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (f : TensorL2 0 k g)
    (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hs : tsupport κ ⊆ (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (Ω : Set E)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let μ := (Module.finBasis ℝ E).addHaar.restrict Ω
    let δ := fun y => TauCeti.chartVolumeDensity (I := I) a (χ.symm y)
    let R := tensorResolventL2 g 0 k f
    let V := fun F => tensorL2ChartObservation g F a hK ha Ω hΩ
    let N := metricCovariantAlong g B ⟨gradientFun g κ, gradientFun_smooth g hκ⟩
    (∫ y, δ y * laplacian (LeviCivita g) g κ (χ.symm y) * V B R y ∂μ) +
      2 * inner ℝ R (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k N)) +
      (∫ y, δ y * κ (χ.symm y) * V (roughLap0SField g B) R y ∂μ) =
      ∫ y, δ y * κ (χ.symm y) * V B (R - f) y ∂μ := by
  let S := tensor0SFieldSmulByFun ∞ κ hκ B
  let R := tensorResolventL2 g 0 k f
  let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
    (smoothCovariantFieldToTensor g k)
  have htrans := tensorResolventL2_inner_smooth_covariant_test g f S
  change inner ℝ R (T (S - roughLap0SField g S)) = inner ℝ f (T S) at htrans
  rw [_root_.map_sub, inner_sub_right] at htrans
  have hmain : inner ℝ R (T (roughLap0SField g S)) = inner ℝ (R - f) (T S) := by
    rw [inner_sub_left]
    linarith only [htrans]
  have he := roughLap0SField_smul_gradient g B κ hκ
  change roughLap0SField g S = _ at he
  rw [he, _root_.map_add, _root_.map_add, _root_.map_smul, inner_add_right, inner_add_right,
    real_inner_smul_right] at hmain
  have hp := (tensorL2_inner_scalar_test_eq_chartIntegral g B a hK ha Ω hΩ
    (laplacian (LeviCivita g) g κ) (contMDiff_laplacian_LeviCivita g hκ)
    ((tsupport_laplacian_LeviCivita_subset g hκ).trans hs) R).2
  have hq := (tensorL2_inner_scalar_test_eq_chartIntegral g (roughLap0SField g B) a hK ha Ω hΩ
    κ hκ hs R).2
  have hw := (tensorL2_inner_scalar_test_eq_chartIntegral g B a hK ha Ω hΩ κ hκ hs (R - f)).2
  dsimp only
  rw [← hp, ← hq, ← hw]
  exact hmain

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
