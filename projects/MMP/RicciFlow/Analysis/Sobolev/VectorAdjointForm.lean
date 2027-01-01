/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCoreDensity
import RicciFlow.Geometry.Measure.VectorAdjointForm
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Completed vector adjoint forms

Actual covariant energy and curvature pairings extend the original compact
vector form to the native H¹ and L² completions.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

private lemma abs_bilin_le_of_quadratic {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    {K : ℝ} (hbound : ∀ v, |B v v| ≤ K * ‖v‖ ^ 2) (v w : V) :
    |B v w| ≤ K * ‖v‖ * ‖w‖ := by
  have hzero : ∀ x y : V, ‖x‖ = 0 → B x y = 0 := by
    intro x y hx
    have hxx : B x x = 0 := by
      have h := hbound x
      rw [hx] at h
      simpa using h
    have hxy : ⟪x, y⟫_ℝ = 0 := by
      have h := norm_inner_le_norm (𝕜 := ℝ) x y
      rw [hx, zero_mul] at h
      exact norm_le_zero_iff.mp h
    have hp : ∀ t : ℝ, 0 ≤ (K * ‖y‖ ^ 2 - B y y) * (t * t) +
        (-2 * B x y) * t + 0 := by
      intro t
      have h := (le_abs_self (B (x + t • y) (x + t • y))).trans
        (hbound (x + t • y))
      rw [norm_add_sq_real, hx, real_inner_smul_right, hxy, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs] at h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hB y x, hxx] at h
      nlinarith
    have hd := discrim_le_zero hp
    rw [discrim] at hd
    nlinarith [sq_nonneg (B x y)]
  by_cases hv : ‖v‖ = 0
  · rw [hzero v w hv, hv]
    simp
  by_cases hw : ‖w‖ = 0
  · rw [hB v w, hzero w v hw, hw]
    simp
  let u := ‖v‖⁻¹ • v
  let z := ‖w‖⁻¹ • w
  have hn : ‖v‖ ≠ 0 := hv
  have hm : ‖w‖ ≠ 0 := hw
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  have hz : ‖z‖ = 1 := by simp [z, norm_smul, hm]
  have hp := hbound (u + z)
  have hq := hbound (u - z)
  have he : B (u + z) (u + z) - B (u - z) (u - z) = 4 * B u z := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB z u]
    ring
  have hab : |4 * B u z| ≤ K * (‖u + z‖ ^ 2 + ‖u - z‖ ^ 2) := by
    rw [← he]
    exact (abs_sub _ _).trans (by nlinarith)
  rw [parallelogram_law_with_norm ℝ u z, hu, hz] at hab
  have hub : |B u z| ≤ K := by rw [abs_mul] at hab; norm_num at hab; linarith
  have hvu : v = ‖v‖ • u := by simp [u, smul_smul, hn]
  have hwz : w = ‖w‖ • z := by simp [z, smul_smul, hm]
  calc
    |B v w| = ‖v‖ * ‖w‖ * |B u z| := by
      conv_lhs => rw [hvu, hwz]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_norm]
      ring
    _ ≤ K * ‖v‖ * ‖w‖ := by nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]


private def completedBilin {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    UniformSpace.Completion V →L[ℝ] UniformSpace.Completion V →L[ℝ] ℝ :=
  B.fromCompletion.flip.fromCompletion.flip

private lemma completedBilin_coe {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : completedBilin B v w = B v w := by
  simp [completedBilin]

private lemma completedBilin_bound {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {K : ℝ}
    (hb : ∀ v w, |B v w| ≤ K * ‖v‖ * ‖w‖)
    (v w : UniformSpace.Completion V) : |completedBilin B v w| ≤ K * ‖v‖ * ‖w‖ := by
  refine UniformSpace.Completion.induction_on₂ v w
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x y
  simpa only [completedBilin_coe, UniformSpace.Completion.norm_coe] using hb x y

private lemma metric_bilin_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) {K : ℝ}
    (hb : ∀ v, |B v v| ≤ K * D.inner v v) (v w : V) :
    |B v w| ≤ K * Real.sqrt (D.inner v v) * Real.sqrt (D.inner w w) := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module ℝ V := inferInstance
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module ℝ V := modV
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hn (z : V) : D.inner z z = ‖z‖ ^ 2 := by
    simpa only [MetricFiberData.toCore_inner D] using real_inner_self_eq_norm_sq z
  simpa only [hn, Real.sqrt_sq (norm_nonneg _)] using
    abs_bilin_le_of_quadratic B hB (by simpa only [hn] using hb) v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- A quadratic Ricci bound gives the sharp physical mixed bound, including
zero vectors and zero-dimensional tangent spaces. -/
theorem ricciTensor_mixed_bound (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (x : M) (v w : TangentSpace I x) :
    |ricciTensor g x v w| ≤ K * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
  metric_bilin_bound (tangentMetricData g x).metric (ricciTensorBilin g x)
    (ricciTensor_symm g x) (hR x) v w

private lemma integrable_ricci (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (X : ∀ x, TangentSpace I x)) :
    Integrable (fun x => ricciTensor g x (X x) (Y x)) (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply (ricciTensor_pairing_contMDiff g X.contMDiff Y.contMDiff).continuous
    |>.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hX (fun x hx => by
    have hz : X x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    rw [hz, (ricciTensor g x).map_zero₂])

omit [I.Boundaryless] in
private lemma integrable_scalar (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (X : ∀ x, TangentSpace I x)) :
    Integrable (fun x => metricScalarAt g x * g.inner x (X x) (Y x))
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm : ContMDiff I 𝓘(ℝ) ∞ (fun x => g.inner x (X x) (Y x)) := by
    have h : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : M => (⟨x, g.inner x (X x) (Y x)⟩ :
          TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
      ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (b := id) g.contMDiff X.contMDiff Y.contMDiff
    intro x
    exact (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp (h x)
  have hc : Continuous (fun x => metricScalarAt g x * g.inner x (X x) (Y x)) :=
    (metricScalar_smooth g).continuous.mul hm.continuous
  apply hc.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hX (fun x hx => by
    have hz : X x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    rw [hz, (g.inner x).map_zero₂, mul_zero])

private def ricciCore (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 1 0 →ₗ[ℝ] SmoothCcTensor g 1 0 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun S T => ∫ x, ricciTensor g x
    (reconstructVectorField g S x) (reconstructVectorField g T x) ∂riemannianVolumeMeasure I M g)
    (fun S T U => by
      simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, add_apply]
      exact integral_add (integrable_ricci g _ _ (hasCompactSupport_reconstructVectorField g S))
        (integrable_ricci g _ _ (hasCompactSupport_reconstructVectorField g T)))
    (fun c S T => by
      simp only [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun S T U => by
      simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply]
      exact integral_add (integrable_ricci g _ _ (hasCompactSupport_reconstructVectorField g S))
        (integrable_ricci g _ _ (hasCompactSupport_reconstructVectorField g S)))
    (fun c S T => by
      simp only [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _)


private def scalarCore (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 1 0 →ₗ[ℝ] SmoothCcTensor g 1 0 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun S T => ∫ x, metricScalarAt g x * g.inner x
    (reconstructVectorField g S x) (reconstructVectorField g T x) ∂riemannianVolumeMeasure I M g)
    (fun S T U => by
      simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, add_apply, mul_add]
      exact integral_add (integrable_scalar g _ _ (hasCompactSupport_reconstructVectorField g S))
        (integrable_scalar g _ _ (hasCompactSupport_reconstructVectorField g T)))
    (fun c S T => by
      simp only [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (metricScalarAt g _)]
      exact integral_const_mul _ _)
    (fun S T U => by
      simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, mul_add]
      exact integral_add (integrable_scalar g _ _ (hasCompactSupport_reconstructVectorField g S))
        (integrable_scalar g _ _ (hasCompactSupport_reconstructVectorField g S)))
    (fun c S T => by
      simp only [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (metricScalarAt g _)]
      exact integral_const_mul _ _)

private lemma ricciCore_symm (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 1 0) :
    ricciCore g S T = ricciCore g T S := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => ricciTensor_symm g x _ _

omit [I.Boundaryless] in
private lemma scalarCore_symm (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 1 0) :
    scalarCore g S T = scalarCore g T S := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => congrArg (metricScalarAt g x * ·) (g.symm x _ _)

private lemma ricciCore_bound (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (S T : SmoothCcTensor g 1 0) : |ricciCore g S T| ≤ K * ‖S‖ * ‖T‖ := by
  apply abs_bilin_le_of_quadratic (ricciCore g) (ricciCore_symm g) _ S T
  intro U
  calc
    |ricciCore g U U| ≤ ∫ x, |ricciTensor g x
        (reconstructVectorField g U x) (reconstructVectorField g U x)|
        ∂riemannianVolumeMeasure I M g := abs_integral_le_integral_abs
    _ ≤ ∫ x, K * g.inner x (reconstructVectorField g U x) (reconstructVectorField g U x)
        ∂riemannianVolumeMeasure I M g :=
      integral_mono (integrable_ricci g _ _ (hasCompactSupport_reconstructVectorField g U)).abs
        ((integrable_reconstructVectorField g U U).const_mul K) (fun x => hR x _)
    _ = K * ‖U‖ ^ 2 := by
      rw [integral_const_mul, ← norm_sq_reconstructVectorField, UniformSpace.Completion.norm_coe]

omit [I.Boundaryless] in
private lemma scalarCore_bound (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (S T : SmoothCcTensor g 1 0) : |scalarCore g S T| ≤ K * ‖S‖ * ‖T‖ := by
  apply abs_bilin_le_of_quadratic (scalarCore g) (scalarCore_symm g) _ S T
  intro U
  calc
    |scalarCore g U U| ≤ ∫ x, |metricScalarAt g x * g.inner x
        (reconstructVectorField g U x) (reconstructVectorField g U x)|
        ∂riemannianVolumeMeasure I M g := abs_integral_le_integral_abs
    _ ≤ ∫ x, K * g.inner x (reconstructVectorField g U x) (reconstructVectorField g U x)
        ∂riemannianVolumeMeasure I M g := by
      apply integral_mono
        (integrable_scalar g _ _ (hasCompactSupport_reconstructVectorField g U)).abs
        ((integrable_reconstructVectorField g U U).const_mul K)
      intro x
      dsimp only
      rw [abs_mul, abs_of_nonneg (metric_inner_self_nonneg g x _)]
      exact mul_le_mul_of_nonneg_right (hS x) (metric_inner_self_nonneg g x _)
    _ = K * ‖U‖ ^ 2 := by
      rw [integral_const_mul, ← norm_sq_reconstructVectorField, UniformSpace.Completion.norm_coe]

/-- The Ricci pairing on the original tensor L² completion, determined by actual
compact vector integrals and a physical quadratic Ricci bound. -/
def vectorL2RicciForm (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ :=
  completedBilin ((ricciCore g).mkContinuous₂ K (by
    simpa only [Real.norm_eq_abs] using ricciCore_bound g hR))

/-- The scalar-volume pairing on the original tensor L² completion, determined
by actual compact vector integrals and a physical scalar-curvature bound. -/
def vectorL2ScalarForm (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ :=
  completedBilin ((scalarCore g).mkContinuous₂ K (by
    simpa only [Real.norm_eq_abs] using scalarCore_bound g hS))

/-- The completed Ricci form has the sharp curvature-controlled mixed bound. -/
theorem vectorL2RicciForm_bound (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (u v : TensorL2 1 0 g) : |vectorL2RicciForm g hR u v| ≤ K * ‖u‖ * ‖v‖ :=
  completedBilin_bound _ (ricciCore_bound g hR) u v

omit [I.Boundaryless] in
/-- The completed scalar-volume form has the sharp physical scalar bound. -/
theorem vectorL2ScalarForm_bound (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K) (u v : TensorL2 1 0 g) :
    |vectorL2ScalarForm g hS u v| ≤ K * ‖u‖ * ‖v‖ :=
  completedBilin_bound _ (scalarCore_bound g hS) u v


/-- The completed Ricci form retains the integrable actual compact pairing. -/
theorem vectorL2RicciForm_core (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (fun x => ricciTensor g x (X.val x) (Y.val x))
        (riemannianVolumeMeasure I M g) ∧
      vectorL2RicciForm g hR (compactTangentTensorEquiv g X : TensorL2 1 0 g)
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        ∫ x, ricciTensor g x (X.val x) (Y.val x) ∂riemannianVolumeMeasure I M g := by
  refine ⟨integrable_ricci g _ _ X.property, ?_⟩
  unfold vectorL2RicciForm
  rw [completedBilin_coe]
  change ricciCore g (compactTangentTensorEquiv g X) (compactTangentTensorEquiv g Y) = _
  have hx := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply X)
  have hy := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply Y)
  change reconstructVectorField g (compactTangentTensorEquiv g X) = X.val at hx
  change reconstructVectorField g (compactTangentTensorEquiv g Y) = Y.val at hy
  change (∫ x, ricciTensor g x (reconstructVectorField g (compactTangentTensorEquiv g X) x)
    (reconstructVectorField g (compactTangentTensorEquiv g Y) x)
    ∂riemannianVolumeMeasure I M g) = _
  rw [hx, hy]

omit [I.Boundaryless] in
/-- The completed scalar-volume form retains the integrable actual compact pairing. -/
theorem vectorL2ScalarForm_core (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (fun x => metricScalarAt g x * g.inner x (X.val x) (Y.val x))
        (riemannianVolumeMeasure I M g) ∧
      vectorL2ScalarForm g hS (compactTangentTensorEquiv g X : TensorL2 1 0 g)
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        ∫ x, metricScalarAt g x * g.inner x (X.val x) (Y.val x)
          ∂riemannianVolumeMeasure I M g := by
  refine ⟨integrable_scalar g _ _ X.property, ?_⟩
  unfold vectorL2ScalarForm
  rw [completedBilin_coe]
  change scalarCore g (compactTangentTensorEquiv g X) (compactTangentTensorEquiv g Y) = _
  have hx := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply X)
  have hy := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply Y)
  change reconstructVectorField g (compactTangentTensorEquiv g X) = X.val at hx
  change reconstructVectorField g (compactTangentTensorEquiv g Y) = Y.val at hy
  change (∫ x, metricScalarAt g x * g.inner x
    (reconstructVectorField g (compactTangentTensorEquiv g X) x)
    (reconstructVectorField g (compactTangentTensorEquiv g Y) x)
    ∂riemannianVolumeMeasure I M g) = _
  rw [hx, hy]

/-- The Ricci form is symmetric on the native completion. -/
theorem vectorL2RicciForm_symm (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (u v : TensorL2 1 0 g) : vectorL2RicciForm g hR u v = vectorL2RicciForm g hR v u := by
  refine UniformSpace.Completion.induction_on₂ u v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro S T
  unfold vectorL2RicciForm
  rw [completedBilin_coe, completedBilin_coe]
  exact ricciCore_symm g S T

omit [I.Boundaryless] in
/-- The scalar-volume form is symmetric on the native completion. -/
theorem vectorL2ScalarForm_symm (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K) (u v : TensorL2 1 0 g) :
    vectorL2ScalarForm g hS u v = vectorL2ScalarForm g hS v u := by
  refine UniformSpace.Completion.induction_on₂ u v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro S T
  unfold vectorL2ScalarForm
  rw [completedBilin_coe, completedBilin_coe]
  exact scalarCore_symm g S T

private lemma mass_norm_le (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 1 0) :
    ‖TensorH1ComplToTensorL2 g 1 0 a‖ ≤ ‖a‖ := by
  refine UniformSpace.Completion.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro S
  rw [UniformSpace.Completion.norm_coe]
  change ‖TensorH1ComplToTensorL2 g 1 0 (smoothToTensorH1Compl g 1 0 S)‖ ≤ ‖S‖
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

/-- The native vector Dirichlet energy is H¹ inner product minus its actual L² mass. -/
def vectorH1Energy (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 →L[ℝ] ℝ :=
  (innerSL ℝ : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 →L[ℝ] ℝ) -
    (innerSL ℝ : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ).bilinearComp
      (TensorH1ComplToTensorL2 g 1 0) (TensorH1ComplToTensorL2 g 1 0)

/-- Evaluation retains the original two native inner products. -/
theorem vectorH1Energy_apply (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 1 0) :
    vectorH1Energy g a b = ⟪a, b⟫_ℝ -
      ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ := rfl

/-- Native vector energy is symmetric. -/
theorem vectorH1Energy_symm (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 1 0) :
    vectorH1Energy g a b = vectorH1Energy g b a := by
  simp only [vectorH1Energy_apply, real_inner_comm]

/-- Energy is nonnegative and equals the exact squared-norm defect. -/
theorem vectorH1Energy_self (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 1 0) :
    0 ≤ vectorH1Energy g a a ∧
      vectorH1Energy g a a = ‖a‖ ^ 2 - ‖TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 := by
  rw [vectorH1Energy_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact ⟨sub_nonneg.mpr (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (mass_norm_le g a)), rfl⟩

/-- The mixed vector energy has coefficient-one H¹ control. -/
theorem vectorH1Energy_bound (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 1 0) :
    |vectorH1Energy g a b| ≤ ‖a‖ * ‖b‖ := by
  have hb : ∀ c : TensorH1Compl g 1 0, |vectorH1Energy g c c| ≤ 1 * ‖c‖ ^ 2 := by
    intro c
    rw [abs_of_nonneg (vectorH1Energy_self g c).1, (vectorH1Energy_self g c).2, one_mul]
    exact sub_le_self _ (sq_nonneg _)
  simpa only [one_mul, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
    abs_bilin_le_of_quadratic
    (ContinuousLinearMap.toLinearMap₁₂ (vectorH1Energy g)) (vectorH1Energy_symm g) hb a b

/-- Native vector energy agrees with actual integrable Levi-Civita Hom energy
on every compact smooth linear trial, without an injectivity assumption. -/
theorem vectorH1Energy_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun (J u) x).toLinearMap ((LeviCivita g).toFun (J v) x).toLinearMap)
      (riemannianVolumeMeasure I M g) ∧
    vectorH1Energy g (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ u))
      (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ v)) =
      ∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (J u) x).toLinearMap ((LeviCivita g).toFun (J v) x).toLinearMap
        ∂riemannianVolumeMeasure I M g := by
  refine ⟨integrable_vectorCore_covariant g J hJ u v, ?_⟩
  rw [vectorH1Energy_apply, inner_vectorCoreToTensorH1,
    TensorH1ComplToTensorL2_vectorCoreToTensorH1, TensorH1ComplToTensorL2_vectorCoreToTensorH1,
    inner_vectorCoreToTensor]
  exact add_sub_cancel_left _ _


/-- The completed adjoint form is native covariant energy plus the physical
Ricci and scalar-volume forms pulled back along the original mass map. -/
def vectorH1AdjointForm (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 →L[ℝ] ℝ :=
  vectorH1Energy g + (vectorL2RicciForm g hR).bilinearComp
    (TensorH1ComplToTensorL2 g 1 0) (TensorH1ComplToTensorL2 g 1 0) +
    (vectorL2ScalarForm g hS).bilinearComp
      (TensorH1ComplToTensorL2 g 1 0) (TensorH1ComplToTensorL2 g 1 0)

/-- Evaluation uses exactly the energy, Ricci and scalar-volume summands. -/
theorem vectorH1AdjointForm_apply (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (a b : TensorH1Compl g 1 0) :
    vectorH1AdjointForm g hR hS a b = vectorH1Energy g a b +
      vectorL2RicciForm g hR (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 b) +
      vectorL2ScalarForm g hS (TensorH1ComplToTensorL2 g 1 0 a)
        (TensorH1ComplToTensorL2 g 1 0 b) := rfl

/-- The completed physical adjoint form is symmetric. -/
theorem vectorH1AdjointForm_symm (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (a b : TensorH1Compl g 1 0) :
    vectorH1AdjointForm g hR hS a b = vectorH1AdjointForm g hR hS b a := by
  rw [vectorH1AdjointForm_apply, vectorH1AdjointForm_apply,
    vectorH1Energy_symm g a b, vectorL2RicciForm_symm g hR,
    vectorL2ScalarForm_symm g hS]

/-- The native H¹ bound is independent of all finite trial dimensions. -/
theorem vectorH1AdjointForm_bound (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (a b : TensorH1Compl g 1 0) :
    |vectorH1AdjointForm g hR hS a b| ≤ (1 + KR + KS) * ‖a‖ * ‖b‖ := by
  have hm : ‖TensorH1ComplToTensorL2 g 1 0 a‖ * ‖TensorH1ComplToTensorL2 g 1 0 b‖ ≤
      ‖a‖ * ‖b‖ := mul_le_mul (mass_norm_le g a) (mass_norm_le g b) (norm_nonneg _) (norm_nonneg _)
  have hr := (vectorL2RicciForm_bound g hR
    (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 b)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm hKR)
  have hs := (vectorL2ScalarForm_bound g hS
    (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 b)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm hKS)
  rw [vectorH1AdjointForm_apply]
  exact (abs_add_le _ _).trans (by
    have he := vectorH1Energy_bound g a b
    have ht := abs_add_le (vectorH1Energy g a b)
      (vectorL2RicciForm g hR (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 b))
    nlinarith)

/-- Gårding's lower bound retains the actual mass norm and sharp curvature controls. -/
theorem vectorH1AdjointForm_garding (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (a : TensorH1Compl g 1 0) :
    vectorH1Energy g a a - (KR + KS) * ‖TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 ≤
      vectorH1AdjointForm g hR hS a a := by
  have hr := (abs_le.mp (vectorL2RicciForm_bound g hR
    (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 a))).1
  have hs := (abs_le.mp (vectorL2ScalarForm_bound g hS
    (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 a))).1
  rw [vectorH1AdjointForm_apply]
  nlinarith

/-- Adding the explicit curvature shift controls the whole original H¹ norm. -/
theorem vectorH1AdjointForm_shift_bound (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (a : TensorH1Compl g 1 0) :
    ‖a‖ ^ 2 ≤ vectorH1AdjointForm g hR hS a a +
      (KR + KS + 1) * ‖TensorH1ComplToTensorL2 g 1 0 a‖ ^ 2 := by
  have h := vectorH1AdjointForm_garding g hR hS a
  rw [(vectorH1Energy_self g a).2] at h
  nlinarith

/-- The physically shifted completed form is coercive in the native H¹ topology. -/
theorem vectorH1AdjointForm_coercive (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) :
    let massForm : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 →L[ℝ] ℝ :=
      (innerSL ℝ : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ).bilinearComp
        (TensorH1ComplToTensorL2 g 1 0) (TensorH1ComplToTensorL2 g 1 0)
    IsCoercive (vectorH1AdjointForm g hR hS + (KR + KS + 1) • massForm) := by
  refine ⟨1, zero_lt_one, fun a => ?_⟩
  change 1 * ‖a‖ * ‖a‖ ≤ vectorH1AdjointForm g hR hS a a +
    (KR + KS + 1) * ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 a⟫_ℝ
  simpa only [real_inner_self_eq_norm_sq, one_mul, ← sq] using
    vectorH1AdjointForm_shift_bound g hR hS a

/-- On every actual compact linear trial, the completed form is the integrable
physical covariant, Ricci and scalar-volume density. -/
theorem vectorH1AdjointForm_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun (J u) x).toLinearMap ((LeviCivita g).toFun (J v) x).toLinearMap +
      ricciTensor g x (J u x) (J v x) + metricScalarAt g x * g.inner x (J u x) (J v x))
      (riemannianVolumeMeasure I M g) ∧
    vectorH1AdjointForm g hR hS (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ u))
      (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ v)) =
      ∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (J u) x).toLinearMap ((LeviCivita g).toFun (J v) x).toLinearMap +
        ricciTensor g x (J u x) (J v x) + metricScalarAt g x * g.inner x (J u x) (J v x)
        ∂riemannianVolumeMeasure I M g := by
  have he := vectorH1Energy_core g J hJ u v
  have hr := vectorL2RicciForm_core g hR ⟨J u, hJ u⟩ ⟨J v, hJ v⟩
  have hs := vectorL2ScalarForm_core g hS ⟨J u, hJ u⟩ ⟨J v, hJ v⟩
  dsimp only at hr hs
  refine ⟨(he.1.add hr.1).add hs.1, ?_⟩
  rw [vectorH1AdjointForm_apply, he.2,
    TensorH1ComplToTensorL2_vectorCoreToTensorH1, TensorH1ComplToTensorL2_vectorCoreToTensorH1]
  change _ + vectorL2RicciForm g hR (compactTangentTensorEquiv g ⟨J u, hJ u⟩ : TensorL2 1 0 g)
      (compactTangentTensorEquiv g ⟨J v, hJ v⟩ : TensorL2 1 0 g) +
    vectorL2ScalarForm g hS (compactTangentTensorEquiv g ⟨J u, hJ u⟩ : TensorL2 1 0 g)
      (compactTangentTensorEquiv g ⟨J v, hJ v⟩ : TensorL2 1 0 g) = _
  rw [hr.2, hs.2]
  exact ((integral_add (he.1.add hr.1) hs.1).trans
    (congrArg (· + ∫ x, metricScalarAt g x * g.inner x (J u x) (J v x)
      ∂riemannianVolumeMeasure I M g) (integral_add he.1 hr.1))).symm

/-- Every existing finite adjoint form is exactly the restriction of the native
completed form; no injection of the coefficient trial space is required. -/
theorem vectorH1AdjointForm_finite {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    vectorH1AdjointForm g hR hS (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ u))
      (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ v)) =
        vectorAdjointForm g J hJ u v :=
  (vectorH1AdjointForm_core g hR hS J hJ u v).2


omit [I.Boundaryless] in
private lemma l2_form_ext (g : SmoothRiemannianMetric I M)
    (B C : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ)
    (h : ∀ X Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      B (compactTangentTensorEquiv g X : TensorL2 1 0 g)
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        C (compactTangentTensorEquiv g X : TensorL2 1 0 g)
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) : B = C := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact h X

/-- Actual compact Ricci integrals determine the completed form uniquely, so
its definition is independent of curvature-bound and proof witnesses. -/
theorem vectorL2RicciForm_unique (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (R : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ)
    (h : ∀ X Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      R (compactTangentTensorEquiv g X : TensorL2 1 0 g)
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        ∫ x, ricciTensor g x (X.val x) (Y.val x) ∂riemannianVolumeMeasure I M g) :
    R = vectorL2RicciForm g hR :=
  l2_form_ext g R _ (fun X Y => (h X Y).trans (vectorL2RicciForm_core g hR X Y).2.symm)

omit [I.Boundaryless] in
/-- Actual compact scalar-volume integrals determine the completed form uniquely,
independently of the particular scalar bound or its proof. -/
theorem vectorL2ScalarForm_unique (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (S : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ)
    (h : ∀ X Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      S (compactTangentTensorEquiv g X : TensorL2 1 0 g)
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        ∫ x, metricScalarAt g x * g.inner x (X.val x) (Y.val x)
          ∂riemannianVolumeMeasure I M g) : S = vectorL2ScalarForm g hS :=
  l2_form_ext g S _ (fun X Y => (h X Y).trans (vectorL2ScalarForm_core g hS X Y).2.symm)

/-- Every alternative extension with the original physical core laws yields the
same adjoint form; neither bounds nor completion choices alter the result. -/
theorem vectorH1AdjointForm_unique (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (R S : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ)
    (A : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 →L[ℝ] ℝ)
    (hr : ∀ X Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      R (compactTangentTensorEquiv g X : TensorL2 1 0 g)
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        ∫ x, ricciTensor g x (X.val x) (Y.val x) ∂riemannianVolumeMeasure I M g)
    (hs : ∀ X Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      S (compactTangentTensorEquiv g X : TensorL2 1 0 g)
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g) =
        ∫ x, metricScalarAt g x * g.inner x (X.val x) (Y.val x)
          ∂riemannianVolumeMeasure I M g)
    (hA : A = vectorH1Energy g + R.bilinearComp
      (TensorH1ComplToTensorL2 g 1 0) (TensorH1ComplToTensorL2 g 1 0) +
      S.bilinearComp (TensorH1ComplToTensorL2 g 1 0) (TensorH1ComplToTensorL2 g 1 0)) :
    A = vectorH1AdjointForm g hR hS := by
  rw [vectorL2RicciForm_unique g hR R hr, vectorL2ScalarForm_unique g hS S hs] at hA
  exact hA

private lemma bilin_tendsto {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : U →L[ℝ] V →L[ℝ] ℝ)
    {x : ℕ → U} {y : ℕ → V} {u : U} {v : V}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun n => B (x n) (y n)) atTop (𝓝 (B u v)) := by
  have hc : Continuous (fun p : U × V => B p.1 p.2) := by fun_prop
  exact (hc.tendsto (u, v)).comp (hx.prodMk_nhds hy)

/-- Both physical curvature pairings converge along every pair of genuine L²
core approximations, with integrability at every index. -/
theorem vectorL2CurvatureForms_core_sequence (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (u v : TensorL2 1 0 g)
    (X Y : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hx : Tendsto (fun n => (compactTangentTensorEquiv g (X n) : TensorL2 1 0 g)) atTop (𝓝 u))
    (hy : Tendsto (fun n => (compactTangentTensorEquiv g (Y n) : TensorL2 1 0 g)) atTop (𝓝 v)) :
    (∀ n, Integrable (fun x => ricciTensor g x ((X n).val x) ((Y n).val x))
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => metricScalarAt g x * g.inner x ((X n).val x) ((Y n).val x))
        (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x, ricciTensor g x ((X n).val x) ((Y n).val x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 (vectorL2RicciForm g hR u v)) ∧
    Tendsto (fun n => ∫ x, metricScalarAt g x * g.inner x ((X n).val x) ((Y n).val x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 (vectorL2ScalarForm g hS u v)) := by
  refine ⟨fun n => ⟨(vectorL2RicciForm_core g hR (X n) (Y n)).1,
    (vectorL2ScalarForm_core g hS (X n) (Y n)).1⟩, ?_, ?_⟩
  · exact (bilin_tendsto (vectorL2RicciForm g hR) hx hy).congr'
      (Filter.Eventually.of_forall fun n => (vectorL2RicciForm_core g hR (X n) (Y n)).2)
  · exact (bilin_tendsto (vectorL2ScalarForm g hS) hx hy).congr'
      (Filter.Eventually.of_forall fun n => (vectorL2ScalarForm_core g hS (X n) (Y n)).2)

/-- Every genuine H¹ core approximation retains both the physical covariant
pairing limit and the full adjoint pairing limit, with every-index integrability. -/
theorem vectorH1AdjointForm_core_sequence (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (a b : TensorH1Compl g 1 0)
    (X Y : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    let J := (compactlySupportedSmoothTangentSections I M).subtype
    let hJ := compactlySupportedSmoothTangentSections_support (I := I) (M := M)
    let lift := fun U => smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ U)
    let q := fun U V x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun (J U) x).toLinearMap ((LeviCivita g).toFun (J V) x).toLinearMap
    let total := fun U V x => q U V x + ricciTensor g x (J U x) (J V x) +
      metricScalarAt g x * g.inner x (J U x) (J V x)
    Tendsto (fun n => lift (X n)) atTop (𝓝 a) →
    Tendsto (fun n => lift (Y n)) atTop (𝓝 b) →
    (∀ n, Integrable (q (X n) (Y n)) (riemannianVolumeMeasure I M g) ∧
      Integrable (total (X n) (Y n)) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x, q (X n) (Y n) x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 (vectorH1Energy g a b)) ∧
    Tendsto (fun n => ∫ x, total (X n) (Y n) x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 (vectorH1AdjointForm g hR hS a b)) := by
  intro J hJ lift q total hx hy
  refine ⟨fun n => ⟨(vectorH1Energy_core g J hJ (X n) (Y n)).1,
    (vectorH1AdjointForm_core g hR hS J hJ (X n) (Y n)).1⟩, ?_, ?_⟩
  · exact (bilin_tendsto (vectorH1Energy g) hx hy).congr'
      (Filter.Eventually.of_forall fun n => (vectorH1Energy_core g J hJ (X n) (Y n)).2)
  · exact (bilin_tendsto (vectorH1AdjointForm g hR hS) hx hy).congr'
      (Filter.Eventually.of_forall fun n =>
        (vectorH1AdjointForm_core g hR hS J hJ (X n) (Y n)).2)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
