/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyCoreTrial

/-! # The actual logarithmic gradient discrepancy -/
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

/-- Unnormalized gradient discrepancy for the entropy trial. -/
def nativeEntropyGradientCost (g : SmoothRiemannianMetric I M) (ρ v : Sc) (q : ℝ) (x : M) : ℝ :=
  let w := gradFun g v x - q • gradFun g (fun y => Real.log (ρ y)) x
  g.inner x w w

/-- The Laplacian is required only at the clock being tested.
Both energies are finite, with no gradient supremum bound. -/
def nativeEntropyGradientContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (k : Lp ℝ 2 μ) (ρ v : Sc) (q : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) →
    hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let L := fun y => Real.log (ρ y)
    let E := normGradSqFun g v
    let F := normGradSqFun g L
    let W := nativeEntropyGradientCost g ρ v q
    Integrable E ν → Integrable F ν → Integrable (ΔG g v) ν →
    Integrable W ν ∧ (∀ x, 0 ≤ W x) ∧
      (∫ x, W x ∂ν) = (∫ x, E x ∂ν) + 2 * q * (∫ x, ΔG g v x ∂ν) +
        q ^ 2 * (∫ x, F x ∂ν)

open DifferentialGeometry.Analysis
open private integral_pairing_bound pointwise_quadratic from
  RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private variation_green from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherVariation
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

omit [T2Space M] [SigmaCompactSpace M] in
private lemma mixed_energy (g : SmoothRiemannianMetric I M) (v w : Sc) (ν : Measure M)
    (hv : Integrable (normGradSqFun g v) ν) (hw : Integrable (normGradSqFun g w) ν) :
    Integrable (fun x => g.inner x (gradFun g v x) (gradFun g w x)) ν := by
  refine (hv.add hw).mono' (contMDiff_g_inner_of_smooth_sections g
    (gradG g v) (gradG g w)).continuous.aestronglyMeasurable ?_
  filter_upwards [] with x
  have h := pointwise_quadratic g x (gradFun g v x) (gradFun g w x) 1
  have h₁ := h 1 one_pos
  have h₂ := h (-1) one_pos
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply, normGradSqFun_def]
  constructor <;> linarith only [h₁, h₂]

private lemma weighted_flux_zero (g : SmoothRiemannianMetric I M) (ρ v : Sc)
    (hr : ∀ x, 0 < ρ x) (hc : hasRowCutoffs g ρ) :
    let μ := riemannianVolumeMeasure I M g
    let W := smoothSmul (ρ : M → ℝ) ρ.contMDiff (gradG g v)
    Integrable (fun x => ρ x * normGradSqFun g v x) μ →
    Integrable (divergenceG g W) μ → (∫ x, divergenceG g W x ∂μ) = 0 := by
  intro μ W hi hd
  obtain ⟨χ, hs, hb, ht, hg⟩ := hc
  have hlim : Tendsto (fun j => ∫ x, χ j x * divergenceG g W x ∂μ) atTop
      (𝓝 (∫ x, divergenceG g W x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖divergenceG g W x‖)
      (fun j => (compact_scalar_green g W _ (hs j)).2.1.aestronglyMeasurable) hd.norm
    · intro j
      filter_upwards [] with x
      rw [norm_mul, Real.norm_eq_abs (χ j x), abs_of_nonneg (hb j x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb j x).2
    · filter_upwards [] with x
      simpa only [one_mul] using (ht x).mul_const (divergenceG g W x)
  have hz : (∫ x, divergenceG g W x ∂μ) ^ 2 ≤
      (∫ x, ρ x * normGradSqFun g v x ∂μ) * 0 := by
    refine le_of_tendsto_of_tendsto' (hlim.pow 2) (hg.const_mul _) ?_
    intro j
    obtain ⟨hp, _, he⟩ := compact_scalar_green g W _ (hs j)
    have hb' := (variation_green g ρ (χ j) (hs j)).2.1
    have hq := integral_pairing_bound _ _ _ hi hb' hp
    rw [he, neg_sq] at hq
    apply hq
    intro r x
    change 0 ≤ ρ x * normGradSqFun g v x * (r * r) +
      g.inner x (ρ x • gradFun g v x) (gradFun g (χ j) x) * (2 * r) +
        ρ x * normGradSqFun g (χ j) x
    rw [map_smul, smul_apply, smul_eq_mul]
    exact pointwise_quadratic g x _ _ _ _ (hr x)
  rw [mul_zero] at hz
  exact sq_eq_zero_iff.mp (hz.antisymm (sq_nonneg _))

private lemma weighted_flux_green (g : SmoothRiemannianMetric I M) (ρ v : Sc)
    (hr : ∀ x, 0 < ρ x) (hc : hasRowCutoffs g ρ)
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (he : ⇑ρ =ᵐ[riemannianVolumeMeasure I M g] k) :
    let ν := nativeRowMeasure (riemannianVolumeMeasure I M g) k
    let P := fun x => g.inner x (gradFun g v x) (gradFun g (fun y => Real.log (ρ y)) x)
    Integrable (normGradSqFun g v) ν → Integrable P ν → Integrable (ΔG g v) ν →
    (∫ x, P x ∂ν) = -(∫ x, ΔG g v x ∂ν) := by
  intro ν P hv hp hd
  let μ := riemannianVolumeMeasure I M g
  let W := smoothSmul (ρ : M → ℝ) ρ.contMDiff (gradG g v)
  have hw := fisher_reweight μ k he hr
  have hdiv : divergenceG g W = fun x => ρ x * (P x + ΔG g v x) := by
    funext x
    have hlog := Real.hasDerivAt_log (hr x).ne'
    have hρ : gradFun g ρ x = ρ x • gradFun g (fun y => Real.log (ρ y)) x := by
      rw [gradFun_comp g hlog.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x),
        hlog.deriv, smul_smul, mul_inv_cancel₀ (hr x).ne', one_smul]
    have hx := divergence_g_smoothSmul g ρ ρ.contMDiff (gradG g v) x
    rw [tangentSectionAction_eq_inner_grad_g g ρ (gradG g v) x] at hx
    change divergenceG g W x = ρ x * ΔG g v x +
      g.inner x (gradFun g v x) (gradFun g ρ x) at hx
    rw [hρ, map_smul, smul_eq_mul] at hx
    rw [mul_add, add_comm]
    exact hx
  have h := hw (fun x => P x + ΔG g v x)
  have hi : Integrable (divergenceG g W) μ := by
    rw [hdiv]
    exact h.1.mp (hp.add hd)
  have hz := weighted_flux_zero g ρ v hr hc ((hw _).1.mp hv) hi
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hp hd, h.2, ← hdiv]
  exact hz

/-- The cross term is the actual weighted Laplacian at the given
clock. Remove spatial cutoffs before expanding the integrated square. -/
theorem native_entropy_gradient (g : SmoothRiemannianMetric I M) :
    nativeEntropyGradientContract g := by
  unfold nativeEntropyGradientContract
  intro μ k ρ v q he hr hc ν L E₀ F W hv hf hd
  let l : Sc := ⟨L, fun y =>
    (Real.contDiffAt_log.mpr (hr y).ne').contMDiffAt.comp y (ρ.contMDiff y)⟩
  let P := fun x => g.inner x (gradFun g v x) (gradFun g L x)
  have hp : Integrable P ν := mixed_energy g v l ν hv hf
  have hG : (∫ x, P x ∂ν) = -(∫ x, ΔG g v x ∂ν) :=
    weighted_flux_green g ρ v hr hc k he hv hp hd
  have hW : W = fun x => E₀ x - 2 * q * P x + q ^ 2 * F x := by
    funext x
    simp only [W, nativeEntropyGradientCost, E₀, F, P, L, normGradSqFun_def, map_sub,
      sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (gradFun g (fun y => Real.log (ρ y)) x) (gradFun g v x)]
    ring
  have hi : Integrable (fun x => E₀ x - 2 * q * P x) ν := hv.sub (hp.const_mul _)
  refine ⟨?_, fun x => metric_inner_self_nonneg g x _, ?_⟩
  · rw [hW]
    exact hi.add (hf.const_mul _)
  rw [hW, integral_add hi (hf.const_mul _), integral_sub hv (hp.const_mul _),
    integral_const_mul, integral_const_mul, hG]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
