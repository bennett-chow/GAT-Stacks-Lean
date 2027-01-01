/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameL2Coefficients
/-!
# Actual coefficient means and Poincare transfer on covariant H1

The mean-zero space is the closed kernel of the coefficient-integral map applied
to the actual L2 value of the covariant completion. It is therefore a complete
Hilbert subspace. On smooth forms it means that every actual frame coefficient
has zero Riemannian integral.

An actual scalar variance estimate, with ordinary exterior derivative energy,
passes to every form degree with exactly the same constant. The proof first
sums the scalar estimates on actual smooth coefficients, then uses the proved
dense smooth core to pass to H1, and only then restricts to the mean-zero kernel.
Thus it does not assume density of smooth mean-zero forms. The scalar variance
estimate itself is a separate geometric input; no collapse-uniform scalar gap
is claimed here.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariant H1 forms whose actual L2 coefficient integrals all vanish. -/
def meanZeroFrameH1 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    Submodule ℝ (FrameH1 g X k) :=
  ((coefficientIntegralsL2 g X hframe horth k).comp (FrameH1.value g X k)).ker

/-- The canonical inherited normed-space structure on the nested closed submodule. -/
instance meanZeroFrameH1NormedSpace (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    NormedSpace ℝ (meanZeroFrameH1 g X hframe horth k) :=
  (meanZeroFrameH1 g X hframe horth k).normedSpace

/-- The canonical inherited inner product; the existing submodule norm is unchanged. -/
instance meanZeroFrameH1InnerProductSpace (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    InnerProductSpace ℝ (meanZeroFrameH1 g X hframe horth k) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := FrameH1 g X k)
    (meanZeroFrameH1 g X hframe horth k)

/-- The actual mean-zero condition defines a closed subspace. -/
theorem meanZeroFrameH1_isClosed (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    IsClosed (meanZeroFrameH1 g X hframe horth k : Set (FrameH1 g X k)) :=
  ContinuousLinearMap.isClosed_ker _

instance (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    CompleteSpace (meanZeroFrameH1 g X hframe horth k) :=
  (meanZeroFrameH1_isClosed g X hframe horth k).completeSpace_coe

/-- The completed kernel agrees with the usual coefficient mean-zero condition. -/
theorem toFrameH1_mem_meanZeroFrameH1_iff (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    toFrameH1 g X k α ∈ meanZeroFrameH1 g X hframe horth k ↔
      ∀ v : Fin k → ι, integralSmooth g (formCoefficient X α v) = 0 :=
  coefficientIntegralsL2_smooth_eq_zero_iff g X hframe horth α

variable [I.Boundaryless]

/-- Scalar exterior derivative energy is the sum of the actual frame derivative energies. -/
theorem scalarExteriorDerivativeEnergy_eq (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (f : C^∞⟮I, M; ℝ⟯) :
    l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
      (exteriorDerivative (zeroFormLinearEquiv.symm f)) =
      ∑ i, integralSmooth g ((directionalDerivative (X i) f)^2) := by
  have hc (v : Fin 0 → ι) : formCoefficient X (zeroFormLinearEquiv.symm f) v = f := by
    ext x
    change (zeroFormLinearEquiv.symm f x) (fun j => X (v j) x) = f x
    rw [Subsingleton.elim (fun j => X (v j) x) (0 : Fin 0 → TangentSpace I x)]
    exact congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  rw [← formDerivativeEnergy_zero_eq_ordinary g D X hframe horth hD]
  unfold formDerivativeEnergy
  simp only [hc, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton]

/-- Transfer a scalar variance bound to normalized smooth forms in every degree. -/
theorem l2Pairing_le_scalar_variance (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (P b : ℝ)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ} (α : DifferentialForm I M k) :
    l2Pairing g k α α ≤ P * formDerivativeEnergy g X α +
      b * ‖coefficientIntegralsL2 g X hframe horth k (toFormL2 g k α)‖^2 := by
  have hs : (∑ v : Fin k → ι, integralSmooth g ((formCoefficient X α v)^2)) ≤
      ∑ v : Fin k → ι, (P * ∑ i, integralSmooth g
        ((directionalDerivative (X i) (formCoefficient X α v))^2) +
          b * (integralSmooth g (formCoefficient X α v))^2) := by
    apply Finset.sum_le_sum
    intro v _
    simpa only [scalarExteriorDerivativeEnergy_eq g D X hframe horth hD] using
      hP (formCoefficient X α v)
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)
  rw [l2Pairing_self_eq_coefficients g X hframe horth,
    coefficientIntegralsL2_smooth_norm_sq]
  refine h.trans_eq ?_
  unfold formDerivativeEnergy
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- The variance estimate extends over the actual dense smooth core of covariant H1. -/
theorem FrameH1.value_norm_sq_le_variance (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (P b : ℝ)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ} (u : FrameH1 g X k) :
    ‖value g X k u‖^2 ≤ P * ‖coefficientDerivative g X k u‖^2 +
      b * ‖coefficientIntegralsL2 g X hframe horth k (value g X k u)‖^2 := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [value_toFrameH1, coefficientDerivative_toFrameH1,
    toFormL2_norm_sq, coefficientDerivativeJet_norm_sq]
  exact l2Pairing_le_scalar_variance g D X hframe horth hD P b hP α

/-- On the actual mean-zero kernel, the scalar Poincare constant is unchanged. -/
theorem meanZeroFrameH1_poincare (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (P b : ℝ)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ} (u : meanZeroFrameH1 g X hframe horth k) :
    ‖FrameH1.value g X k u‖^2 ≤ P * ‖FrameH1.coefficientDerivative g X k u‖^2 := by
  have h := FrameH1.value_norm_sq_le_variance g D X hframe horth hD P b hP (u : FrameH1 g X k)
  have hz : coefficientIntegralsL2 g X hframe horth k (FrameH1.value g X k u) = 0 := u.property
  simpa only [hz, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] using h

end DifferentialGeometry.Geometry.Hodge.Frame
