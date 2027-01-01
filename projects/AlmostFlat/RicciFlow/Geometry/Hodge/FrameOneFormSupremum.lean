/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOneFormPowerEnergy
import RicciFlow.Analysis.Moser.ScalarPowerGain

/-! # Pointwise control of actual one-form families from their first-order source

The actual weighted power-energy producer and the scalar Sobolev iteration
apply to the same positive regularized family norm and the same scaled metric
volume measure. Only the genuine first-order source and the metric Sobolev
constant are analytic inputs.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual finite-output one-form family obeys a pointwise bound from its
ordinary first-order source, scalar Sobolev inequality, and true L2 norm. -/
theorem sqrt_regularized_oneForm_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : σ → DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hsource : ∀ x, (∑ a, ordinaryFormPairingDensity g (α a) (α a) x) ≤
      B * regularizedFormFamilyPower X α ε hε 1 x)
    (b : ℝ) (hb : 0 < b) {S κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
        S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) +
          ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g)) :
    let r := regularizedFormFamilyPower X α ε hε 1
    let n := (Fintype.card ι : ℝ)
    let A := (8 / 3 : ℝ) * ((40 * n + 1) * B + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)
    let C := max 1 (S * (1 + A))
    ∀ x, Real.sqrt (r x) ≤ Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2)) *
        Real.sqrt (∫ y, r y ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) := by
  intro r n A C
  let μ := riemannianVolumeMeasure I M g
  let ν := (ENNReal.ofReal b) • μ
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasure ν := μ.smul_finite ENNReal.ofReal_ne_top
  let : ν.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul μ (ENNReal.ofReal_ne_zero_iff.mpr hb)
  have hr (x : M) : 0 < r x := by
    rw [regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one]
    exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun a _ =>
      normalizedMetric_inner_self_nonneg g _ _ _)
  exact Analysis.Moser.sqrt_le_of_power_gradient_bound g r hr hS hκ hsob
    (fun m hm => integral_oneForm_power_gradient_le_smul g D X hframe horth hD
      α ε hε hT hB hsource b hb.le hm)

end DifferentialGeometry.Geometry.Hodge.Frame
