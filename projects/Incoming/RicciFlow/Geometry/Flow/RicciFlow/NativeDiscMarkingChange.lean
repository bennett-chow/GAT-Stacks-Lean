/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPolar

/-! # Weighted laws from smooth trace increments -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- Geometric tests chosen without any smoothed distance. It is enough
to have a trace whose applied potential gives the density increment.
The measure before the increment must have a common finite majorant. -/
def nativeDiscFiberTests {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (j : X → Y) : Prop :=
  ∃ (ν : Measure X) (b A : ℝ), IsFiniteMeasure ν ∧ 0 < b ∧ 0 ≤ A ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : X, b ≤ ν.real {a} ∨
      ∃ (σ : Measure X) (S : Set X) (d : ℕ) (c D L m : ℝ)
        (T : (Y → ℝ) → X → ℝ) (R : X → ℝ) (ℓ : Y → ℝ),
        σ ≤ ν ∧ a ∈ closure S ∧ 0 < c ∧ 0 < D ∧ 0 < L ∧ 0 < m ∧
        b ≤ c * D * m / (2 * L) ∧
        (∀ᶠ y in 𝓝[S] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
          d c D (L / t ^ d) (fun _ => 1) y) ∧
        nativeDiscSymmetricTrace h σ j T R ∧ (∫ x, R x ∂σ) ≤ A ∧
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ ∧ (∀ x, |ℓ (j x)| ≤ A * (1 - Real.log t)) ∧
        (∀ᵐ x ∂σ, 0 ≤ 1 + T ℓ x) ∧
        (∀ᵐ x ∂σ.restrict (Metric.ball a t), m ≤ t ^ d * (1 + T ℓ x))

/-- Turn the signed trace identities into the weighted Green identities
with the same trial and a common bound on the partition cost. -/
def nativeDiscMarkingChangeContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
    (j : X → Y) (T : (Y → ℝ) → X → ℝ) (R : X → ℝ) (W ℓ : Y → ℝ) (J A α : ℝ),
    (∀ f : Y → ℝ, Continuous f → Measurable (f ∘ j)) →
    nativeDiscSymmetricTrace h σ j T R → 0 ≤ J → (∫ x, R x ∂σ) ≤ A →
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ W → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ →
    (∀ᵐ x ∂σ, 0 ≤ 1 + T ℓ x) →
    ∀ (p u q : X → ℝ), nativePartitionGreen σ p α (J * ∫ x, R x ∂σ) →
    (∫ x, ℓ (j x) * T ℓ x ∂σ) = -(∫ x, q x ∂σ) →
    (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, ψ (W (j x)) * T ℓ x ∂σ) = -(∫ x, deriv ψ (W (j x)) * u x ∂σ)) →
    let k := fun x => 1 + T ℓ x
    let μ := σ.withDensity (fun x => ENNReal.ofReal (k x))
    Integrable k σ ∧ Integrable (ℓ ∘ j) σ ∧ Integrable (ℓ ∘ j) μ ∧
    nativePartitionGreen σ p α (J * A) ∧
    (∫ x, q x ∂σ) = (∫ x, ℓ (j x) ∂σ) - ∫ x, ℓ (j x) ∂μ ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, ψ (W (j x)) ∂μ) = (∫ x, ψ (W (j x)) ∂σ) - ∫ x, deriv ψ (W (j x)) * u x ∂σ

private lemma increment_change {X : Type*} [MeasurableSpace X] (σ : Measure X)
    (k f : X → ℝ) (hk : Integrable k σ) (hp : ∀ᵐ x ∂σ, 0 ≤ 1 + k x)
    (hf : Integrable f σ) (hi : Integrable (fun x => f x * k x) σ) :
    let μ := σ.withDensity (fun x => ENNReal.ofReal (1 + k x))
    Integrable f μ ∧ (∫ x, f x ∂μ) = (∫ x, f x ∂σ) + ∫ x, f x * k x ∂σ := by
  have hm := (aemeasurable_const (b := (1 : ℝ)) |>.add hk.aemeasurable).ennreal_ofReal
  have ht : ∀ᵐ x ∂σ, ENNReal.ofReal (1 + k x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (1 + k x)).toReal • f x) =ᵐ[σ]
      (fun x => f x + f x * k x) := by
    filter_upwards [hp] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, add_mul, one_mul, mul_comm (k x)]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hm ht).mpr
    ((integrable_congr he).mpr (hf.add hi)),
    (integral_withDensity_eq_integral_toReal_smul₀ hm ht f).trans
      ((integral_congr_ae he).trans (integral_add hf hi))⟩

/-- Change from the signed trace to the positive weighted measure
before evaluating either Green identity. -/
theorem native_disc_marking_change : nativeDiscMarkingChangeContract := by
  intro F _ _ _ Y _ _ _ _ h X _ σ _ j T R W ℓ J A α hj hsym hJ hR hw hl hp
    p u q hpart hsq htest k μ
  have hi : Integrable (T ℓ) σ := by
    simpa only [one_mul] using (hsym.2.2 (fun _ => 1) ℓ contMDiff_const hl).1
  have hk : Integrable k σ := (integrable_const 1).add hi
  have hcont (a : Y → ℝ) (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ a) : Integrable (a ∘ j) σ := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuous.continuousOn
    exact Integrable.of_bound (hj a ha.continuous).aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _ (mem_univ _))
  have hchange (a : Y → ℝ) (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ a) :=
    increment_change σ (T ℓ) (a ∘ j) hi hp (hcont a ha) (hsym.2.2 a ℓ ha hl).1
  refine ⟨hk, hcont ℓ hl, (hchange ℓ hl).1, ?_, ?_, ?_⟩
  · obtain ⟨n, G, H, hg, hi', hb, he⟩ := hpart
    exact ⟨n, G, H, hg, hi', hb.trans (mul_le_mul_of_nonneg_left hR hJ), he⟩
  · have he := (hchange ℓ hl).2
    simp only [Function.comp_apply] at he
    rw [he, hsq]
    ring
  intro ψ hψ
  have hψ' : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ψ := contMDiff_iff_contDiff.mpr hψ
  have he := (hchange (ψ ∘ W) (hψ'.comp hw)).2
  simp only [Function.comp_apply] at he
  rw [he, htest ψ hψ, sub_eq_add_neg]

end DifferentialGeometry.PDE.RicciFlow
end
