/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ScalarH1
import RicciFlow.Geometry.Hodge.FrameL2Coefficients
/-!
# Actual form coefficients in the existing scalar Sobolev completion

The normalized ordered coefficients of an actual smooth form define a finite
family of scalar H1 elements. Parseval and the exact factorial normalization
show that this map preserves the actual frame first-order norm. It therefore
extends to a linear isometry on the geometric H1 completion, and its measured
scalar values agree with the existing coefficients of the actual L2 value.
No surjectivity onto unrestricted ordered arrays is asserted. The frame need
only be smooth and orthonormal; no parallelness or torsion bound is required.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Analysis.Laplacian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem scalar_coefficient_h1_energy (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (f : C^∞⟮I, M; ℝ⟯) :
    ‖smoothToH1Compl g (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm f))‖^2 =
      integralSmooth g (f^2) + ∑ i, integralSmooth g ((directionalDerivative (X i) f)^2) := by
  rw [smoothScalar_frameH1_norm g X hframe horth, toFrameH1_norm_sq]
  have hc (v : Fin 0 → ι) : formCoefficient X (zeroFormLinearEquiv.symm f) v = f := by
    ext x
    change (zeroFormLinearEquiv.symm f x) (fun j => X (v j) x) = f x
    rw [Subsingleton.elim (fun j => X (v j) x) (0 : Fin 0 → TangentSpace I x)]
    exact congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  rw [← toFormL2_norm_sq, toFormL2_zeroForm_norm_sq]
  simp only [formDerivativeEnergy, hc, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, Finset.sum_singleton]

/-- Actual smooth ordered coefficients in scalar H1, scaled by the degree factorial. -/
def coefficientH1Jet (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] PiLp 2 (fun _ : Fin k → ι => H1Compl g) :=
  (Real.sqrt (k.factorial : ℝ))⁻¹ •
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.pi fun v =>
      (smoothToH1Compl g).toLinearMap.comp ((zeroFormSmoothScalarEquiv g).toLinearMap.comp
        (zeroFormLinearEquiv.symm.toLinearMap.comp (formCoefficientLinear X k v)))))

/-- The actual scalar Sobolev coefficient norm is the geometric frame H1 energy. -/
theorem coefficientH1Jet_norm_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    ‖coefficientH1Jet g X k α‖^2 = l2Pairing g k α α + formDerivativeEnergy g X α := by
  change ‖(Real.sqrt (k.factorial : ℝ))⁻¹ •
    WithLp.toLp 2 (fun v : Fin k → ι => smoothToH1Compl g
      (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm (formCoefficient X α v))))‖^2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp_rw [scalar_coefficient_h1_energy g X hframe horth]
  rw [Finset.sum_add_distrib, mul_add, l2Pairing_self_eq_coefficients g X hframe horth]
  congr 1
  unfold formDerivativeEnergy
  congr 1
  exact Finset.sum_comm

/-- Actual all-degree frame H1 forms map isometrically into finite scalar Sobolev data. -/
def coefficientH1Isometry (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    FrameH1 g X k →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin k → ι => H1Compl g) :=
  (coefficientH1Jet g X k).extendOfIsometry (toFrameH1_denseRange g X k) (fun α => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coefficientH1Jet_norm_sq g X hframe horth, toFrameH1_norm_sq])

/-- The completed Sobolev coefficient map agrees with the actual smooth coefficients. -/
theorem coefficientH1Isometry_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    coefficientH1Isometry g X hframe horth k (toFrameH1 g X k α) =
      coefficientH1Jet g X k α := by
  unfold coefficientH1Isometry
  apply LinearMap.extendOfIsometry_eq

/-- The scalar Sobolev coefficients preserve the actual measured L2 values. -/
theorem coefficientH1Isometry_value (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) :
    H1ComplToLp g (coefficientH1Isometry g X hframe horth k u v) =
      zeroFormL2ToLp g (coefficientL2Isometry g X hframe horth k (FrameH1.value g X k u) v) := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [coefficientH1Isometry_smooth, FrameH1.value_toFrameH1,
    coefficientL2Isometry_apply_smooth]
  change H1ComplToLp g ((Real.sqrt (k.factorial : ℝ))⁻¹ • smoothToH1Compl g
    (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm (formCoefficient X α v)))) =
      zeroFormL2ToLp g ((Real.sqrt (k.factorial : ℝ))⁻¹ •
        toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v)))
  rw [map_smul, map_smul, H1ComplToLp_smoothToH1Compl, zeroFormL2ToLp_smooth]
  rfl
end DifferentialGeometry.Geometry.Hodge.Frame
