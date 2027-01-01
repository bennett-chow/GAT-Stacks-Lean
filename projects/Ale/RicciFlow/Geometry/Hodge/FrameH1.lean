/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameEnergyEquivalence
import RicciFlow.Geometry.Hodge.H1Graph
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend
/-!
# Actual covariant first-order completion and its joint Hodge graph realization

The frame first-order space is the closure of the actual smooth value and
coefficient-derivative jet in a Hilbert direct sum. Derivative coefficients are
scaled by `1/sqrt(k!)`, so the squared smooth norm is exactly the normalized
L2 energy plus the actual covariant derivative energy in a parallel orthonormal
frame. Smooth forms have dense range by construction, with an explicit proof.

The proved two-sided Gaffney inequalities give a continuous linear equivalence
with the actual joint d/delta graph completion. This equivalence preserves L2
values, and proves that the covariant completion's value projection is injective.
Degree zero has an exact energy identity; every degree is covered. No faithful
embedding or first-order estimate is supplied as a field or hypothesis.

This is the completion of smooth covariant first-order forms in the given
parallel frame. Equality with maximal weak-derivative domains and local Sobolev
coordinate characterizations are not asserted here.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}

/-- Actual ordered form evaluation as a linear map to smooth scalar functions. -/
def formCoefficientLinear (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : ℕ) (v : Fin k → ι) : DifferentialForm I M k →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun α := formCoefficient X α v
  map_add' α β := by ext x; rfl
  map_smul' c α := by ext x; rfl

/-- The actual smooth scalar directional derivative as a linear map. -/
def directionalDerivativeLinear (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := directionalDerivative X
  map_add' f h := by
    ext x
    change mvfderiv I ((f : M → ℝ) + (h : M → ℝ)) x (X x) = _
    rw [mvfderiv_add f.mdifferentiableAt h.mdifferentiableAt]
    rfl
  map_smul' c f := by
    ext x
    change mvfderiv I ((fun _ : M => c) • (f : M → ℝ)) x (X x) = _
    rw [mvfderiv_smul mdifferentiableAt_const f.mdifferentiableAt, mvfderiv_const]
    simp
    rfl

variable [T2Space M] [CompactSpace M] [Fintype ι]

/-- Scalar zero-form L2 energy agrees with the actual integral of the square. -/
theorem toFormL2_zeroForm_norm_sq (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    ‖toFormL2 g 0 (zeroFormLinearEquiv.symm f)‖^2 = integralSmooth g (f^2) := by
  rw [toFormL2_norm_sq]
  change (∫ x, (normalizedMetric g 0).inner x _ _ ∂riemannianVolumeMeasure I M g) = _
  simp only [normalizedMetric_inner_zero]
  have he (x : M) : (zeroFormLinearEquiv.symm f x) 0 = f x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  change (∫ x, _ ∂riemannianVolumeMeasure I M g) =
    ∫ x, (f x)^2 ∂riemannianVolumeMeasure I M g
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (congrArg₂ (fun a b : ℝ => a * b) (he x) (he x)).trans (pow_two (f x)).symm

/-- Hilbert direct sum of the actual value and normalized derivative coefficients. -/
abbrev FrameH1Jet (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  WithLp 2 (FormL2 g k × PiLp 2 (fun _ : ι × (Fin k → ι) => FormL2 g 0))

/-- Actual scalar coefficient derivatives with the degree factorial normalization. -/
def coefficientDerivativeJet (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] PiLp 2 (fun _ : ι × (Fin k → ι) => FormL2 g 0) :=
  (Real.sqrt (k.factorial : ℝ))⁻¹ •
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
      (toFormL2 g 0).comp (zeroFormLinearEquiv.symm.toLinearMap.comp
        ((directionalDerivativeLinear (X j.1)).comp (formCoefficientLinear X k j.2)))))

/-- The actual smooth first-order coefficient jet as a linear map. -/
def smoothFrameH1Jet (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] FrameH1Jet (ι := ι) g k :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((toFormL2 g k).prod (coefficientDerivativeJet g X k))

/-- The derivative jet has exactly the actual normalized frame derivative energy. -/
theorem coefficientDerivativeJet_norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) :
    ‖coefficientDerivativeJet g X k α‖^2 = formDerivativeEnergy g X α := by
  change ‖(Real.sqrt (k.factorial : ℝ))⁻¹ •
    WithLp.toLp 2 (fun j : ι × (Fin k → ι) =>
      toFormL2 g 0 (zeroFormLinearEquiv.symm
        (directionalDerivative (X j.1) (formCoefficient X α j.2))))‖^2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [toFormL2_zeroForm_norm_sq, Fintype.sum_prod_type]
  rfl

/-- The smooth jet norm is exactly L2 plus actual normalized derivative energy. -/
theorem smoothFrameH1Jet_norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) :
    ‖smoothFrameH1Jet g X k α‖^2 = l2Pairing g k α α + formDerivativeEnergy g X α := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖toFormL2 g k α‖^2 + ‖coefficientDerivativeJet g X k α‖^2 = _
  rw [toFormL2_norm_sq, coefficientDerivativeJet_norm_sq]

/-- Closure of the actual smooth frame first-order jets. -/
def frameH1Submodule (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    Submodule ℝ (FrameH1Jet (ι := ι) g k) :=
  (LinearMap.range (smoothFrameH1Jet g X k)).topologicalClosure

/-- Hilbert completion of actual smooth first-order frame jets. -/
abbrev FrameH1 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) := frameH1Submodule g X k

instance (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) : CompleteSpace (FrameH1 g X k) :=
  inferInstanceAs (CompleteSpace (LinearMap.range (smoothFrameH1Jet g X k)).topologicalClosure)

/-- Canonical linear map of smooth forms to the first-order completion. -/
def toFrameH1 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] FrameH1 g X k :=
  (smoothFrameH1Jet g X k).codRestrict (frameH1Submodule g X k)
    (fun α => (LinearMap.range (smoothFrameH1Jet g X k)).le_topologicalClosure ⟨α, rfl⟩)

/-- Actual L2 value projection of the frame completion. -/
def FrameH1.value (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    FrameH1 g X k →L[ℝ] FormL2 g k :=
  (WithLp.fstL 2 ℝ _ _).comp (frameH1Submodule g X k).subtypeL

/-- Smooth forms are dense in this particular covariant completion. -/
theorem toFrameH1_denseRange (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DenseRange (toFrameH1 g X k) := by
  change DenseRange (Set.inclusion (show Set.range (smoothFrameH1Jet g X k) ⊆
    closure (Set.range (smoothFrameH1Jet g X k)) from subset_closure) ∘
    Set.rangeFactorization (smoothFrameH1Jet g X k))
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- Exact actual smooth first-order energy of the canonical embedding. -/
theorem toFrameH1_norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) :
    ‖toFrameH1 g X k α‖^2 = l2Pairing g k α α + formDerivativeEnergy g X α :=
  smoothFrameH1Jet_norm_sq g X α

/-- Continuous normalized coefficient-derivative projection. -/
def FrameH1.coefficientDerivative (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    FrameH1 g X k →L[ℝ] PiLp 2 (fun _ : ι × (Fin k → ι) => FormL2 g 0) :=
  (WithLp.sndL 2 ℝ _ _).comp (frameH1Submodule g X k).subtypeL

/-- The completed value agrees with the actual smooth L2 embedding. -/
theorem FrameH1.value_toFrameH1 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) : value g X k (toFrameH1 g X k α) = toFormL2 g k α := rfl

/-- The completed derivative agrees with actual smooth coefficient derivatives. -/
theorem FrameH1.coefficientDerivative_toFrameH1 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : DifferentialForm I M k) :
    coefficientDerivative g X k (toFrameH1 g X k α) = coefficientDerivativeJet g X k α := rfl

/-- Exact decomposition of the completed norm into value and derivative norms. -/
theorem FrameH1.norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ} (u : FrameH1 g X k) :
    ‖u‖^2 = ‖value g X k u‖^2 + ‖coefficientDerivative g X k u‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (u : FrameH1Jet (ι := ι) g k)

/-- The smooth map into the covariant completion is injective. -/
theorem toFrameH1_injective (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    Function.Injective (toFrameH1 g X k) := by
  intro α β h
  apply toFormL2_injective g k
  exact congrArg (FrameH1.value g X k) h

variable [I.Boundaryless] [DecidableEq ι]

/-- Uniform two-sided first-order norm bounds in positive degrees, proved geometrically. -/
theorem exists_frameH1_graph_norm_comparison_succ (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (k : ℕ) :
    ∃ bound : ℝ, And (0 < bound) (∀ α : DifferentialForm I M (k + 1),
      And (‖toFormH1 g (k + 1) α‖ ≤ bound * ‖toFrameH1 g X (k + 1) α‖)
        (‖toFrameH1 g X (k + 1) α‖ ≤ bound * ‖toFormH1 g (k + 1) α‖)) := by
  let q : ℝ := (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
    (Fintype.card ι : ℝ)^6)) * t^2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  refine ⟨Real.sqrt (4 + q), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro α
  have hd := formDerivativeEnergy_le_ordinary g D X hframe horth hD ht hT α
  have ho := ordinaryEnergy_le_formDerivativeEnergy g D X hframe horth hD ht hT α
  have h0 := l2Pairing_self_nonneg g α
  have hn := formDerivativeEnergy_nonneg g X α
  have he := add_nonneg (l2Pairing_self_nonneg g (exteriorDerivative α))
    (l2Pairing_self_nonneg g (codifferential g α))
  change _ ≤ 4 * _ + q * _ at hd ho
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 + q), toFormH1_norm_sq, toFrameH1_norm_sq]
    change l2Pairing g (k + 1) α α +
      (l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g k (codifferential g α) (codifferential g α)) ≤ _
    nlinarith [mul_nonneg hq hn]
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 + q), toFrameH1_norm_sq, toFormH1_norm_sq]
    change _ ≤ (4 + q) * (l2Pairing g (k + 1) α α +
      (l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g k (codifferential g α) (codifferential g α)))
    nlinarith [mul_nonneg hq he]

/-- In degree zero the covariant and ordinary exterior-derivative energies agree. -/
theorem formDerivativeEnergy_zero_eq_ordinary (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 0) :
    formDerivativeEnergy g X α = l2Pairing g 1 (exteriorDerivative α) (exteriorDerivative α) := by
  have he (x : M) : exteriorDerivative α x =
      ContinuousAlternatingMap.uncurryFin (D.alternating 0 α x) := by
    by_contra hn
    have hp := (normalizedMetric g 1).pos x
      (exteriorDerivative α x - ContinuousAlternatingMap.uncurryFin (D.alternating 0 α x))
      (sub_ne_zero.mpr hn)
    have hz := normalizedMetric_exteriorDerivative_sub_uncurryFin_le g D X hframe horth hD α x
    norm_num only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at hz
    exact not_lt_of_ge hz hp
  rw [formDerivativeEnergy_zero_eq_integral_uncurry g D X hframe horth hD]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    congrArg (fun a => (normalizedMetric g 1).inner x a a) (he x).symm

/-- The two actual scalar first-order norms agree exactly. -/
theorem toFrameH1_zero_norm_eq (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 0) :
    ‖toFrameH1 g X 0 α‖ = ‖toFormH1 g 0 α‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [toFrameH1_norm_sq, toFormH1_norm_sq,
    formDerivativeEnergy_zero_eq_ordinary g D X hframe horth hD]
  simp [codifferentialInDegree]

/-- Uniform two-sided first-order norm bounds in every degree. -/
theorem exists_frameH1_graph_norm_comparison (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (k : ℕ) :
    ∃ bound : ℝ, And (0 < bound) (∀ α : DifferentialForm I M k,
      And (‖toFormH1 g k α‖ ≤ bound * ‖toFrameH1 g X k α‖)
        (‖toFrameH1 g X k α‖ ≤ bound * ‖toFormH1 g k α‖)) := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun α => ?_⟩
    rw [toFrameH1_zero_norm_eq g D X hframe horth hD]
    simp
  | succ k => exact exists_frameH1_graph_norm_comparison_succ g D X hframe horth hD ht hT k

/-- The actual covariant completion is continuously linearly equivalent
to the joint graph completion. -/
def frameH1EquivFormH1 (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (k : ℕ) :
    FrameH1 g X k ≃L[ℝ] FormH1 g k :=
  let h := exists_frameH1_graph_norm_comparison g D X hframe horth hD ht hT k
  (LinearEquiv.refl ℝ (DifferentialForm I M k)).extend (toFrameH1 g X k) (toFormH1 g k)
    (toFrameH1_denseRange g X k) ⟨h.choose, fun α => (h.choose_spec.2 α).1⟩
    (toFormH1_denseRange g k) ⟨h.choose, fun α => (h.choose_spec.2 α).2⟩

/-- The completion equivalence is the identity on actual smooth forms. -/
theorem frameH1EquivFormH1_apply_smooth (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) {k : ℕ} (α : DifferentialForm I M k) :
    frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k α) = toFormH1 g k α := by
  unfold frameH1EquivFormH1
  apply LinearEquiv.extend_eq

/-- The equivalence preserves the actual L2 value projection. -/
theorem frameH1EquivFormH1_value (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) {k : ℕ} (u : FrameH1 g X k) :
    FormH1.value g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u) =
      FrameH1.value g X k u := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq ((FormH1.value g k).continuous.comp
      (frameH1EquivFormH1 g D X hframe horth hD ht hT k).continuous)
      (FrameH1.value g X k).continuous) u
  rintro _ ⟨α, rfl⟩
  rw [frameH1EquivFormH1_apply_smooth]
  rfl

/-- Faithful L2 realization of the actual covariant first-order completion. -/
theorem FrameH1.value_injective (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (k : ℕ) :
    Function.Injective (value g X k) := by
  intro u v h
  apply (frameH1EquivFormH1 g D X hframe horth hD ht hT k).injective
  apply FormH1.value_injective g k
  rw [frameH1EquivFormH1_value, frameH1EquivFormH1_value]
  exact h

end DifferentialGeometry.Geometry.Hodge.Frame
