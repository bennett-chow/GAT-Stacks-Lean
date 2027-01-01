/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFluxBounds

/-! # Integrate the normalized flux across the deleted set -/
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

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- Compact Green testing for a smooth vector in weighted L². The
pointwise residual bound supplies the missing divergence integrability. -/
def nativeFluxIntegrationContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν →
    ∀ (F : Vec) (f A S : M → ℝ),
      Integrable (fun x => g.inner x (F x) (F x)) ν →
      Integrable f ν → Integrable A ν → Integrable S ν → (∀ x, 0 ≤ S x) →
      let R := smoothSmul ρ ρ.contMDiff F
      (∀ x, |f x - (ρ x)⁻¹ * divergenceG g R x| ≤ A x + Real.sqrt (S x)) →
      Integrable (divergenceG g R) μ ∧ (∫ x, divergenceG g R x ∂μ) = 0 ∧
        |∫ x, f x ∂ν| ≤ (∫ x, A x ∂ν) + Real.sqrt (∫ x, S x ∂ν)

open DifferentialGeometry.Analysis
open private integral_pairing_bound pointwise_quadratic from
  RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private variation_green from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherVariation
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

private lemma row_flux_zero (g : Met) (ρ : Sc) (F : Vec)
    (hr : ∀ x, 0 < ρ x) (hc : hasRowCutoffs g ρ) :
    let μ := riemannianVolumeMeasure I M g
    let W := smoothSmul (ρ : M → ℝ) ρ.contMDiff F
    Integrable (fun x => ρ x * g.inner x (F x) (F x)) μ →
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
      (∫ x, ρ x * g.inner x (F x) (F x) ∂μ) * 0 := by
    refine le_of_tendsto_of_tendsto' (hlim.pow 2) (hg.const_mul _) ?_
    intro j
    obtain ⟨hp, _, he⟩ := compact_scalar_green g W _ (hs j)
    have hb' := (variation_green g ρ (χ j) (hs j)).2.1
    have hq := integral_pairing_bound _ _ _ hi hb' hp
    rw [he, neg_sq] at hq
    apply hq
    intro r x
    change 0 ≤ ρ x * g.inner x (F x) (F x) * (r * r) +
      g.inner x (ρ x • F x) (gradFun g (χ j) x) * (2 * r) +
        ρ x * normGradSqFun g (χ j) x
    rw [map_smul, smul_apply, smul_eq_mul]
    exact pointwise_quadratic g x _ _ _ _ (hr x)
  rw [mul_zero] at hz
  exact sq_eq_zero_iff.mp (hz.antisymm (sq_nonneg _))

private lemma root_average {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (S : Ω → ℝ) (hi : Integrable S ν) (hp : ∀ x, 0 ≤ S x) :
    Integrable (fun x => Real.sqrt (S x)) ν ∧
      (∫ x, Real.sqrt (S x) ∂ν) ≤ Real.sqrt (∫ x, S x ∂ν) := by
  have h₁ : Integrable (fun _ : Ω => (1 : ℝ)) ν := integrable_const _
  have hr : Integrable (fun x => Real.sqrt (S x)) ν := by
    refine (hi.add h₁).mono' hi.aemeasurable.sqrt.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    nlinarith only [Real.sq_sqrt (hp x), sq_nonneg (Real.sqrt (S x) - 1)]
  refine ⟨hr, (le_abs_self _).trans (Real.abs_le_sqrt ?_)⟩
  have h := integral_pairing_bound _ _ _ h₁ hi hr (fun t x => by
    nlinarith only [Real.sq_sqrt (hp x), sq_nonneg (t + Real.sqrt (S x))])
  simpa only [integral_const, probReal_univ, one_smul, one_mul] using h

/-- Integrate the combined error after proving absolute integrability of
the divergence. No derivative of the density enters the boundary term. -/
theorem native_flux_integration (g : Met) : nativeFluxIntegrationContract g := by
  unfold nativeFluxIntegrationContract
  intro μ ρ k hp he hc ν hν F f A S hF hf ha hs hn R hb
  let P := fun x => (ρ x)⁻¹ * divergenceG g R x
  have hw := fisher_reweight μ k he hp
  obtain ⟨hi, hr⟩ := root_average ν S hs hn
  have hm : Continuous P :=
    (ρ.contMDiff.continuous.inv₀ fun x => (hp x).ne').mul (divergence_g_contMDiff g R).continuous
  have hj : Integrable (fun x => f x - P x) ν := by
    refine (ha.add hi).mono' (hf.aestronglyMeasurable.sub hm.aestronglyMeasurable) ?_
    filter_upwards [] with x
    exact (Real.norm_eq_abs _).le.trans (hb x)
  have ht : Integrable P ν := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hf.sub hj
  have hd := (hw P).1.mp ht
  have hmul : (fun x => ρ x * P x) = divergenceG g R := by
    funext x
    exact mul_inv_cancel_left₀ (hp x).ne' _
  rw [hmul] at hd
  have hz := row_flux_zero g ρ F hp hc ((hw _).1.mp hF) hd
  have hzero : (∫ x, P x ∂ν) = 0 := (hw P).2.trans (by rw [hmul]; exact hz)
  refine ⟨hd, hz, ?_⟩
  have hh :=
    (abs_integral_le_integral_abs (μ := ν) (f := fun x => f x - P x)).trans
      (integral_mono hj.abs (ha.add hi) hb)
  simp only [Pi.add_apply] at hh
  rw [integral_sub hf ht, hzero, sub_zero, integral_add ha hi] at hh
  exact hh.trans (add_le_add le_rfl hr)

end DifferentialGeometry.PDE.RicciFlow
end
