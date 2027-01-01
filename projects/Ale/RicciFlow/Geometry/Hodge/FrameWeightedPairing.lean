/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameBilinearTorsionForms
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
import RicciFlow.Geometry.Hodge.FrameWeightedTest
/-!
# Weighted form tests and the actual integrated covariant principal part

A positive scalar weight built from all coefficients of one form gives a
nonnegative extra derivative term. The first-order torsion remainder keeps the
test undifferentiated. The integrated identity uses actual compact integrability
and the normalized form metric, with no torsion-derivative assumption.

The positivity assertion uses the weight built from that same form; it does not
assert separate positivity for components of a common mixed-degree system.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)

omit [DecidableEq ι] in
/-- Actual scalar weight factors out of the undifferentiated-test torsion remainder. -/
theorem formFirstOrderRemainderDensity_scalarMultiply {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    formFirstOrderRemainderDensity g X α (scalarMultiply f β) x =
      f x * formFirstOrderRemainderDensity g X α β x := by
  simp only [formFirstOrderRemainderDensity, formCoefficient_scalarMultiply,
    ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc, ← Finset.mul_sum]
  ring

include hframe horth hD in
omit [I.Boundaryless] in
/-- The actual weighted form test has the positive normalized scalar-principal energy. -/
theorem weighted_covariant_pairing_ge {k : ℕ}
    (α : DifferentialForm I M k) (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) (x : M) :
    let w := regularizedCoefficientPower (formCoefficient X α) ε hε q
    w x * ∑ i, (normalizedMetric g k).inner x
      (D.alternating k α x (X i x)) (D.alternating k α x (X i x)) ≤
    ∑ i, (normalizedMetric g k).inner x (D.alternating k α x (X i x))
      (D.alternating k (scalarMultiply w α) x (X i x)) := by
  intro w
  have h (i : ι) := weightedCoefficientDerivative_pairing_ge
    (X i) (formCoefficient X α) ε hε hq x
  simp only [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
    formCoefficient_scalarMultiply]
  change w x * ∑ i, (k.factorial : ℝ)⁻¹ *
      ∑ v, directionalDerivative (X i) (formCoefficient X α v) x *
        directionalDerivative (X i) (formCoefficient X α v) x ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hm := mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)
  change (k.factorial : ℝ)⁻¹ * (w x * ∑ v,
      (directionalDerivative (X i) (formCoefficient X α v) x)^2) ≤ _ at hm
  simpa only [pow_two, mul_left_comm, mul_assoc] using hm

variable [CompactSpace M]
omit [DecidableEq ι] in
/-- Actual first-order torsion remainder density is integrable before using its integral. -/
theorem integrable_formFirstOrderRemainderDensity {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) :
    Integrable (formFirstOrderRemainderDensity g X α β) (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g _
    (HasCompactSupport.of_compactSpace _)
  unfold formFirstOrderRemainderDensity
  fun_prop

include hframe horth hD in
/-- Actual prime bilinear energy splits into covariant and undifferentiated-remainder integrals. -/
theorem integral_primePairing_eq_covariant_add_remainder {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) :
    (∫ x, primeFormPairingDensity g D X α β x ∂riemannianVolumeMeasure I M g) =
      (∫ x, ∑ i, (normalizedMetric g (k + 1)).inner x
        (D.alternating (k + 1) α x (X i x)) (D.alternating (k + 1) β x (X i x))
        ∂riemannianVolumeMeasure I M g) +
      ∫ x, formFirstOrderRemainderDensity g X α β x ∂riemannianVolumeMeasure I M g := by
  rw [integral_primeFormPairingDensity_eq_firstOrder g D X hframe horth hD]
  have hi (f h : C^∞⟮I, M; ℝ⟯) : Integrable (fun x => f x * h x)
      (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (f.contMDiff.continuous.mul h.contMDiff.continuous) (HasCompactSupport.of_compactSpace _)
  congr 1
  · simp only [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
      ← Finset.mul_sum, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun v _ =>
      hi (directionalDerivative (X i) (formCoefficient X α v))
        (directionalDerivative (X i) (formCoefficient X β v)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun v _ => hi
      (directionalDerivative (X i) (formCoefficient X α v))
        (directionalDerivative (X i) (formCoefficient X β v)))]
    rfl
  · unfold formFirstOrderRemainderDensity
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ fun j _ =>
      hi (formCoefficient X β (Fin.cons j v))
        (firstOrderRemainderCoefficient g X (fun i => formCoefficient X α (Fin.cons i v)) j))]
    apply Finset.sum_congr rfl
    intro v _
    rw [integral_finsetSum _ (fun j _ => hi
      (formCoefficient X β (Fin.cons j v))
        (firstOrderRemainderCoefficient g X (fun i => formCoefficient X α (Fin.cons i v)) j))]
    rfl
end DifferentialGeometry.Geometry.Hodge.Frame
