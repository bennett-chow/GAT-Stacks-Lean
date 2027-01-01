/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRestartTesting

/-! # Two squares on the actual weighted spaces -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- Two scalar measures and the physical terminal metric. The coefficient
and the signs use the convention div(ρ X) / ρ for both divergences. -/
def nativeTransverseSquaresContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ρ : M → ℝ), (∀ x, 0 ≤ ρ x) →
    ∀ Z V : ∀ x : M, TangentSpace I x,
    let a := fun x => ρ x * g.inner x (Z x) (Z x)
    let b := fun x => ρ x * g.inner x (V x) (V x)
    let p := fun x => ρ x * g.inner x (Z x) (V x)
    let err := fun x => ρ x * g.inner x (V x - Z x) (V x - Z x)
    Integrable a μ → Integrable b μ → Integrable p μ →
    ∀ (σ τ : Measure M) (φ F u G : M → ℝ),
    Integrable (fun x => φ x ^ 2) σ → Integrable (fun x => F x ^ 2) σ →
    Integrable (fun x => φ x * F x) σ → Integrable (fun x => u x ^ 2) τ →
    Integrable (fun x => G x ^ 2) τ → Integrable (fun x => u x * G x) τ →
    (∫ x, p x ∂μ) = -(∫ x, φ x * F x ∂σ) →
    (∫ x, p x ∂μ) = -(∫ x, u x * G x ∂τ) →
    ∀ q r l η θ : ℝ, 0 < l → 0 ≤ θ → 0 ≤ q → 0 ≤ r →
    l / 8 ≤ q - r → q + r ≤ 21 * l / 16 →
    2 * (q - r) * (∫ x, b x ∂μ) + (∫ x, u x ^ 2 ∂τ) ≤ ∫ x, φ x ^ 2 ∂σ →
    (∫ x, a x ∂μ) - 2 * q * (∫ x, F x ^ 2 ∂σ) ≤ 16 * θ →
    2 * r * (∫ x, G x ^ 2 ∂τ) - (∫ x, a x ∂μ) ≤ 16 * θ →
    (∫ x, (φ x + 2 * q * F x) ^ 2 ∂σ) ≤ l * η →
      Integrable err μ ∧ (∫ x, err x ∂μ) ≤ 4 * η + 168 * θ

private lemma scalar_expansion {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {v F : X → ℝ} (hv : Integrable (fun x => v x ^ 2) ν)
    (hF : Integrable (fun x => F x ^ 2) ν) (hp : Integrable (fun x => v x * F x) ν)
    (q : ℝ) : (∫ x, (v x + 2 * q * F x) ^ 2 ∂ν) =
      (∫ x, v x ^ 2 ∂ν) + 4 * q * (∫ x, v x * F x ∂ν) +
        4 * q ^ 2 * (∫ x, F x ^ 2 ∂ν) := by
  have he : (fun x => (v x + 2 * q * F x) ^ 2) =
      fun x => v x ^ 2 + 4 * q * (v x * F x) + 4 * q ^ 2 * F x ^ 2 := by
    funext x
    ring
  have hi : Integrable (fun x => v x ^ 2 + 4 * q * (v x * F x)) ν :=
    hv.add (hp.const_mul _)
  rw [he, integral_add hi (hF.const_mul _),
    integral_add hv (hp.const_mul _), integral_const_mul, integral_const_mul]

private lemma two_lags {q r l η θ a b p S U F G : ℝ}
    (hl : 0 < l) (hθ : 0 ≤ θ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hgap : l / 8 ≤ q - r) (hsum : q + r ≤ 21 * l / 16)
    (he : 2 * (q - r) * b + U ≤ S) (hs : a - 2 * q * F ≤ 16 * θ)
    (ht : 2 * r * G - a ≤ 16 * θ) (hφ : S + 4 * q * -p + 4 * q ^ 2 * F ≤ l * η)
    (hu : 0 ≤ U + 4 * r * -p + 4 * r ^ 2 * G)
    (hn : 0 ≤ b - 2 * p + a) : b - 2 * p + a ≤ 4 * η + 168 * θ := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [he, hφ, hu, mul_le_mul_of_nonneg_right hgap hn,
    mul_le_mul_of_nonneg_left hs hq, mul_le_mul_of_nonneg_left ht hr,
    mul_le_mul_of_nonneg_right hsum hθ]

omit [I.Boundaryless] in
/-- Expand both scalar squares against their own measures and the terminal
square in its physical metric. Use the signed identity at both times. -/
theorem native_transverse_squares (g : SmoothRiemannianMetric I M) :
    nativeTransverseSquaresContract g := by
  unfold nativeTransverseSquaresContract
  intro μ ρ hρ Z V a b p err ha hb hp σ τ φ F u G hφ hF hφF hu hG huG hs ht
    q r l η θ hl hθ hq hr hgap hsum he h1 h2 h3
  have h4 : 0 ≤ ∫ x, (u x + 2 * r * G x) ^ 2 ∂τ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [scalar_expansion hφ hF hφF, neg_eq_iff_eq_neg.mp hs.symm] at h3
  rw [scalar_expansion hu hG huG, neg_eq_iff_eq_neg.mp ht.symm] at h4
  have herr : err = fun x => b x - 2 * p x + a x := by
    funext x
    dsimp only [err, b, p, a]
    simp only [map_sub, sub_apply, g.symm x (V x) (Z x)]
    ring
  have hn : 0 ≤ ∫ x, err x ∂μ := integral_nonneg fun x =>
    mul_nonneg (hρ x) (metric_inner_self_nonneg g x (V x - Z x))
  rw [herr] at hn ⊢
  have hi : Integrable (fun x => b x - 2 * p x) μ := hb.sub (hp.const_mul 2)
  refine ⟨hi.add ha, ?_⟩
  rw [integral_add hi ha, integral_sub hb (hp.const_mul _),
    integral_const_mul] at hn ⊢
  exact two_lags hl hθ hq hr hgap hsum he h1 h2 h3 h4 hn

end DifferentialGeometry.PDE.RicciFlow
end
