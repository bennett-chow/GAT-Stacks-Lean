/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameWeightedPairing
/-!
# Actual covariant bilinear density and the scalar degree

The normalized derivative pairing is taken in the actual metric and summed over
the given frame. Parallel smooth frame coefficients prove its compact
integrability without a separate smooth-connection hypothesis. In degree zero
it agrees pointwise with the ordinary exterior derivative pairing. These facts
provide the scalar half of the genuine coupled residual energy identity.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual frame-summed normalized covariant derivative pairing, in every degree. -/
def covariantFormPairingDensity (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α β : DifferentialForm I M k) (x : M) : ℝ :=
  ∑ i, (normalizedMetric g k).inner x
    (D.alternating k α x (X i x)) (D.alternating k β x (X i x))

/-- A parallel smooth frame makes the actual covariant pairing genuinely integrable. -/
theorem integrable_covariantFormPairingDensity [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M k) :
    Integrable (covariantFormPairingDensity g D X α β) (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g _
    (HasCompactSupport.of_compactSpace _)
  have he : covariantFormPairingDensity g D X α β = fun x => ∑ i,
      (k.factorial : ℝ)⁻¹ * ∑ v, directionalDerivative (X i) (formCoefficient X α v) x *
        directionalDerivative (X i) (formCoefficient X β v) x := by
    funext x
    simp only [covariantFormPairingDensity,
      normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD]
  rw [he]
  fun_prop

/-- In degree zero the actual covariant bilinear density is precisely ordinary exterior energy. -/
theorem covariantFormPairingDensity_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α β : DifferentialForm I M 0) (x : M) :
    covariantFormPairingDensity g D X α β x =
      (normalizedMetric g 1).inner x (exteriorDerivative α x) (exteriorDerivative β x) := by
  have hc (a : DifferentialForm I M 0) (v : Fin 0 → ι) :
      formCoefficient X a v = zeroFormLinearEquiv a := by
    ext y
    change a y (fun j => X (v j) y) = a y 0
    congr 1
    ext j
    exact Fin.elim0 j
  have hd (a : DifferentialForm I M 0) (i : ι) :
      formCoefficient X (exteriorDerivative a) (fun _ : Fin 1 => i) x =
        directionalDerivative (X i) (zeroFormLinearEquiv a) x := by
    have h := exteriorDerivative_ofFunction_apply (zeroFormLinearEquiv a)
      (zeroFormLinearEquiv a).contMDiff x (X i x)
    change formCoefficient X (exteriorDerivative (zeroFormLinearEquiv.symm
      (zeroFormLinearEquiv a))) (fun _ : Fin 1 => i) x = _ at h
    rw [zeroFormLinearEquiv.symm_apply_apply] at h
    exact h
  rw [normalizedMetric_inner_eq_coefficients g X hframe horth]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rw [Tensor0SBundle.sum_fin_one_fun]
  simp only [covariantFormPairingDensity,
    normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
    hc, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique, hd]
end DifferentialGeometry.Geometry.Hodge.Frame
