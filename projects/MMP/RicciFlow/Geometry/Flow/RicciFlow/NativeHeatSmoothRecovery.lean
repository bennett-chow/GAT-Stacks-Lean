/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatWeakLimit
import RicciFlow.Analysis.Sobolev.NativeMetricJetEstimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat

/-! # Normalization and classical recovery of chart heat -/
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

/-- Normalize the weak equation and recover the exact residual of any smooth representative. -/
def nativeHeatSmoothRecoveryContract (Ω : Set P) : Prop :=
  IsOpen Ω → ∀ (μ : Measure P), μ = (ν).restrict Ω →
    ∀ (ρ : F) (A : Fin n → Fin n → F),
    ContDiffOn ℝ ∞ ρ Ω → (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) →
    ∀ (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ Ω (D i) U (some i)) →
      (∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, U p * nativeChartHeatDual ρ A φ p ∂μ) = 0) →
      (∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p τ ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (e j) ∂μ) -
            ∫ p, (ρ p * (0 : Lp ℝ 2 μ) p + fderiv ℝ ρ p τ * U p) * φ p ∂μ) ∧
      ∀ (V : Set P), IsOpen V → V ⊆ Ω → ∀ v : F, ContDiffOn ℝ ∞ v V →
        (U : F) =ᵐ[(ν).restrict V] v → ∀ p ∈ V, nativeChartHeatResidual ρ A v p = 0

open private inside_deriv local_test test_deriv from
  RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual

variable {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
variable {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}

private lemma weighted_test [IsLocallyFiniteMeasure μ] (ho : IsOpen Ω) (U : Lp ℝ 2 μ)
    {a φ : F} (ha : ContDiffOn ℝ ∞ a Ω) (hp : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun p => a p * U p * φ p) μ := by
  have h : MemLp (fun p => a p * φ p) 2 μ :=
    (local_test ho ha hp hs).continuous.memLp_of_hasCompactSupport hc.mul_left
  exact ((Lp.memLp U).integrable_mul h).congr (ae_of_all _ fun p => by
    change U p * (a p * φ p) = a p * U p * φ p
    ring)

private lemma density_transfer (ho : IsOpen Ω) (hμ : μ = (ν).restrict Ω)
    (U : Lp ℝ 2 μ) {ρ φ : F} (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    let L := fun p => U p * fderiv ℝ (fun q => ρ q * φ q) p τ
    Integrable L μ ∧ (∫ p, L p ∂μ) =
      (∫ p, ρ p * U p * fderiv ℝ φ p τ ∂μ) +
        ∫ p, (ρ p * (0 : Lp ℝ 2 μ) p + fderiv ℝ ρ p τ * U p) * φ p ∂μ := by
  intro L
  have hm : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  have ht := weighted_test ho U hρ (test_deriv hp τ) (hc.fderiv_apply ℝ τ)
    ((tsupport_fderiv_apply_subset ℝ τ).trans hs)
  have hd := weighted_test ho U (inside_deriv ho hρ τ) hp hc hs
  have he : L =ᵐ[μ] fun p =>
      ρ p * U p * fderiv ℝ φ p τ + fderiv ℝ ρ p τ * U p * φ p := by
    have hΩ : ∀ᵐ p ∂μ, p ∈ Ω := by rw [hμ]; exact ae_restrict_mem ho.measurableSet
    filter_upwards [hΩ] with p hx
    unfold L
    rw [fderiv_fun_mul ((hρ.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
      (hp.differentiable (by simp) p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  refine ⟨(ht.add hd).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add ht hd]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with p hx
  simp only [hx, Pi.zero_apply, mul_zero, zero_add]

private lemma spatial_transfer (ho : IsOpen Ω)
    {U : Lp ℝ 2 μ} {D : Fin n → Lp ℝ 2 μ}
    (hd : ∀ i, HasProductWeakDerivative μ Ω (D i) U (some i))
    {A : Fin n → Fin n → F} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    {φ : F} (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    let L := fun i j (p : P) =>
      U p * fderiv ℝ (fun q => A i j q * fderiv ℝ φ q (e j)) p (e i)
    Integrable (fun p => ∑ i, ∑ j, L i j p) μ ∧
      (∫ p, ∑ i, ∑ j, L i j p ∂μ) =
        -∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (e j) ∂μ := by
  intro L
  have h (i j : Fin n) := hd i (fun p => A i j p * fderiv ℝ φ p (e j))
    (local_test ho (hA i j) (test_deriv hp (e j))
      ((tsupport_fderiv_apply_subset ℝ _).trans hs)) (hc.fderiv_apply ℝ _).mul_left
    (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans hs))
  have hi (i j) : Integrable (L i j) μ := (h i j).1
  have hj (i) : Integrable (fun p => ∑ j, L i j p) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ fun i _ => hj i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (h i j).2.2.trans (congrArg Neg.neg (integral_congr_ae ?_))
  exact ae_of_all _ fun p => by ring

private lemma residual_vanish (ho : IsOpen Ω)
    {ρ v : F} {A : Fin n → Fin n → F}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hv : ContDiffOn ℝ ∞ v Ω)
    (ht : ∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p in Ω, v p * nativeChartHeatDual ρ A φ p ∂ν) = 0) :
    ∀ p ∈ Ω, nativeChartHeatResidual ρ A v p = 0 := by
  let R := nativeChartHeatResidual ρ A v
  have hR : ContDiffOn ℝ ∞ R Ω :=
    (hρ.mul (inside_deriv ho hv τ)).sub (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      inside_deriv ho ((hA i j).mul (inside_deriv ho hv (e i))) (e j))
  have he : R =ᵐ[(ν).restrict Ω] fun _ => (0 : ℝ) := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hR.continuousOn.locallyIntegrableOn ho.measurableSet)
    intro φ hp hc hs
    have h := (native_chart_heat_dual Ω ho ρ A hρ hA φ hp hc hs).2.2 v hv
    rw [ht φ hp hc hs, eq_neg_iff_add_eq_zero, zero_add] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p h => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hs p) h)))] at h
    simp only [smul_eq_mul]
    simp_rw [mul_comm (φ _)]
    exact h
  exact fun _ hp => Measure.eqOn_open_of_ae_eq he ho hR.continuousOn continuousOn_const hp

/-- Transfer one spatial derivative and keep both terms of the time product rule. -/
theorem native_heat_smooth_recovery (Ω : Set P) : nativeHeatSmoothRecoveryContract Ω := by
  intro ho μ hμ ρ A hρ hA U D hD hq
  constructor
  · intro φ hp hc hs
    obtain ⟨hti, ht⟩ := density_transfer ho hμ U hρ hp hc hs
    obtain ⟨hsi, hsp⟩ := spatial_transfer ho hD hA hp hc hs
    have h := hq φ hp hc hs
    simp only [nativeChartHeatDual, mul_add, Finset.mul_sum] at h
    rw [integral_add hti hsi, ht, hsp] at h
    linarith only [h]
  intro V hv hs v hve he
  apply residual_vanish hv (hρ.mono hs) (fun i j => (hA i j).mono hs) hve
  intro φ hp hc ht
  have h := hq φ hp hc (ht.trans hs)
  have hsub := (native_chart_heat_dual Ω ho ρ A hρ hA φ hp hc (ht.trans hs)).2.1.trans ht
  have hz (p : P) (hx : p ∉ V) : U p * nativeChartHeatDual ρ A φ p = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hsub p) hx))
  have heq : (∫ p in Ω, U p * nativeChartHeatDual ρ A φ p ∂ν) = 0 := by
    exact (congrArg (fun σ : Measure P => ∫ p, U p * nativeChartHeatDual ρ A φ p ∂σ)
      hμ.symm).trans h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hx => hz p (mt (@hs p) hx)), ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    at heq
  exact (integral_congr_ae (he.symm.mul EventuallyEq.rfl)).trans heq

end DifferentialGeometry.PDE.RicciFlow
end
