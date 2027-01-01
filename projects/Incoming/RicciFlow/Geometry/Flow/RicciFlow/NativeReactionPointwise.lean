/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReactionRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSmoothRecovery

/-! # Pointwise equation for smooth lifts with reaction -/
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
open DifferentialGeometry.Analysis
variable {n : ℕ}
local notation "P" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "F" => P → ℝ
local notation "τ" => (jetDirection (n := n) none)
local notation "e" => (fun i : Fin n => jetDirection (some i))
local notation "ν" => (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- Transfer the normalized equation to any smooth representative
with the same reaction term on the open product domain. -/
def nativeReactionPointwiseContract (Ω : Set P) : Prop :=
  IsOpen Ω → ∀ (μ : Measure P), μ = (ν).restrict Ω →
    ∀ (ρ : F) (A : Fin n → Fin n → F) (b : F),
    ContDiffOn ℝ ∞ ρ Ω → (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) → ContDiffOn ℝ ∞ b Ω →
    ∀ (U H : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ Ω (D i) U (some i)) →
      (H =ᵐ[μ] fun p => b p * U p) →
      (∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p τ ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (e j) ∂μ) -
            ∫ p, (ρ p * H p + fderiv ℝ ρ p τ * U p) * φ p ∂μ) →
      ∀ v : F, ContDiffOn ℝ ∞ v Ω → (U : F) =ᵐ[μ] v →
      ∀ p ∈ Ω, nativeChartHeatResidual ρ A v p = ρ p * (b p * v p)

open private inside_deriv local_integrable from
  RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual
open private weighted_test density_transfer spatial_transfer from
  RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSmoothRecovery

variable {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
variable {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}

private lemma dual_reaction (ho : IsOpen Ω) (hμ : μ = (ν).restrict Ω)
    {ρ : F} {A : Fin n → Fin n → F}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (U H : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (hd : ∀ i, HasProductWeakDerivative μ Ω (D i) U (some i))
    {φ : F} (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hw : (∫ p, ρ p * U p * fderiv ℝ φ p τ ∂μ) =
      (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (e j) ∂μ) -
        ∫ p, (ρ p * H p + fderiv ℝ ρ p τ * U p) * φ p ∂μ) :
    (∫ p, U p * nativeChartHeatDual ρ A φ p ∂μ) = -∫ p, ρ p * H p * φ p ∂μ := by
  have hm : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨hti, ht⟩ := density_transfer ho hμ U hρ hp hc hs
  obtain ⟨hsi, hsp⟩ := spatial_transfer ho hd hA hp hc hs
  have hi := weighted_test ho H hρ hp hc hs
  have hj := weighted_test ho U (inside_deriv ho hρ τ) hp hc hs
  have hz : (∫ p, (ρ p * (0 : Lp ℝ 2 μ) p + fderiv ℝ ρ p τ * U p) * φ p ∂μ) =
      ∫ p, fderiv ℝ ρ p τ * U p * φ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with p hx
    simp only [hx, Pi.zero_apply, mul_zero, zero_add]
  simp only [add_mul] at hw
  rw [integral_add hi hj] at hw
  simp only [nativeChartHeatDual, mul_add, Finset.mul_sum]
  rw [integral_add hti hsi, ht, hsp, hz, hw]
  ring

/-- The derivative of the density cancels between the time product
rule and the weak equation. The smooth reaction remains pointwise. -/
theorem native_reaction_pointwise (Ω : Set P) : nativeReactionPointwiseContract Ω := by
  intro ho μ hμ ρ A b hρ hA hb U H D hd hh hw v hv he
  let R := nativeChartHeatResidual ρ A v
  let B := fun p => ρ p * (b p * v p)
  have hR : ContDiffOn ℝ ∞ R Ω :=
    (hρ.mul (inside_deriv ho hv τ)).sub (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      inside_deriv ho ((hA i j).mul (inside_deriv ho hv (e i))) (e j))
  have hB : ContDiffOn ℝ ∞ B Ω := hρ.mul (hb.mul hv)
  have hz : (fun p => R p - B p) =ᵐ[(ν).restrict Ω] fun _ => (0 : ℝ) := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hR.sub hB).continuousOn.locallyIntegrableOn ho.measurableSet)
    intro φ hp hc hs
    have ht := dual_reaction ho hμ hρ hA U H D hd hp hc hs (hw φ hp hc hs)
    have hu : (∫ p, v p * nativeChartHeatDual ρ A φ p ∂μ) =
        -∫ p, B p * φ p ∂μ := by
      refine (integral_congr_ae (he.symm.mul EventuallyEq.rfl)).trans (ht.trans ?_)
      congr 1
      apply integral_congr_ae
      filter_upwards [hh, he] with p h₁ h₂
      simp only [h₁, h₂, B]
    rw [hμ, (native_chart_heat_dual Ω ho ρ A hρ hA φ hp hc hs).2.2 v hv, neg_inj] at hu
    simp only [smul_eq_mul]
    simp_rw [mul_comm (φ _)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (fun p h => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hs p) h)))]
    simp_rw [sub_mul]
    rw [integral_sub (local_integrable ho hR hp hc hs) (local_integrable ho hB hp hc hs)]
    exact sub_eq_zero.mpr hu
  intro p hp
  exact sub_eq_zero.mp
    (Measure.eqOn_open_of_ae_eq hz ho (hR.sub hB).continuousOn continuousOn_const hp)

end DifferentialGeometry.PDE.RicciFlow
end
