/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts

/-! # Transfer of the full heat residual to compact chart tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis
variable {n : ℕ}
local notation "P" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "F" => P → ℝ
local notation "τ" => (jetDirection (n := n) none)
local notation "e" => (fun i : Fin n => jetDirection (some i))
local notation "ν" => (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- Density times the time derivative minus the divergence of the weighted gradient. -/
def nativeChartHeatResidual (ρ : F) (A : Fin n → Fin n → F) (u : F) : F :=
  fun p => ρ p * fderiv ℝ u p τ -
    ∑ i, ∑ j, fderiv ℝ (fun q => A i j q * fderiv ℝ u q (e i)) p (e j)

/-- Negative formal adjoint. The time derivative acts on the density as well. -/
def nativeChartHeatDual (ρ : F) (A : Fin n → Fin n → F) (φ : F) : F :=
  fun p => fderiv ℝ (fun q => ρ q * φ q) p τ +
    ∑ i, ∑ j, fderiv ℝ (fun q => A i j q * fderiv ℝ φ q (e j)) p (e i)

/-- The coefficients need only be smooth on the open cylinder. -/
def nativeChartHeatDualContract (Ω : Set P) : Prop :=
  IsOpen Ω → ∀ (ρ : F) (A : Fin n → Fin n → F),
    ContDiffOn ℝ ∞ ρ Ω → (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) →
    ∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ContDiff ℝ ∞ (nativeChartHeatDual ρ A φ) ∧
      tsupport (nativeChartHeatDual ρ A φ) ⊆ tsupport φ ∧
      ∀ u : F, ContDiffOn ℝ ∞ u Ω →
        (∫ p in Ω, u p * nativeChartHeatDual ρ A φ p ∂ν) =
          -∫ p in Ω, nativeChartHeatResidual ρ A u p * φ p ∂ν

variable {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
variable {φ u a : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

private lemma inside_deriv (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (v : P) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ u p v) Ω := by
  exact (hu.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private lemma test_deriv (h : ContDiff ℝ ∞ φ) (v : P) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ φ p v) := by
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

private lemma local_test (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ContDiff ℝ ∞ (fun p => a p * φ p) := by
  exact (ha.mul hp.contDiffOn).contDiff_of_tsupport_subset ho (tsupport_mul_subset_right.trans hs)

private lemma local_integrable (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun p => a p * φ p) ((ν).restrict Ω) := by
  exact ((local_test ho ha hp hs).continuous.integrable_of_hasCompactSupport hc.mul_left).restrict

private lemma test_flux (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (v w : P) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ (fun q => a q * fderiv ℝ φ q w) p v) ∧
    tsupport (fun p => fderiv ℝ (fun q => a q * fderiv ℝ φ q w) p v) ⊆ tsupport φ := by
  have hd : tsupport (fun p => fderiv ℝ φ p w) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset (f := φ) ℝ w
  have h' : tsupport (fun p => a p * fderiv ℝ φ p w) ⊆ tsupport φ :=
    tsupport_mul_subset_right.trans hd
  refine ⟨test_deriv (local_test ho ha (test_deriv hp w) (hd.trans hs)) v, ?_⟩
  exact (tsupport_fderiv_apply_subset ℝ v).trans h'

private lemma flux_transfer (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (v w : P) :
    (∫ p in Ω, u p * fderiv ℝ (fun q => a q * fderiv ℝ φ q w) p v ∂ν) =
      ∫ p in Ω, fderiv ℝ (fun q => a q * fderiv ℝ u q v) p w * φ p ∂ν := by
  have hd := (tsupport_fderiv_apply_subset (f := φ) ℝ w).trans hs
  have h₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn (μ := ν) ho
    (hu.of_le (by simp)) ((local_test ho ha (test_deriv hp w) hd).of_le (by simp))
    (hc.fderiv_apply ℝ w).mul_left (tsupport_mul_subset_right.trans hd) v
  have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn (μ := ν) ho
    ((ha.mul (inside_deriv ho hu v)).of_le (by simp)) (hp.of_le (by simp)) hc hs w
  rw [h₁, ← neg_eq_iff_eq_neg.mpr h₂]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

private lemma chart_sum (f : Fin n → Fin n → F)
    (hf : ∀ i j, Integrable (f i j) ((ν).restrict Ω)) :
    Integrable (fun p => ∑ i, ∑ j, f i j p) ((ν).restrict Ω) ∧
    (∫ p in Ω, ∑ i, ∑ j, f i j p ∂ν) = ∑ i, ∑ j, ∫ p in Ω, f i j p ∂ν := by
  have hi (i : Fin n) : Integrable (fun p => ∑ j, f i j p) ((ν).restrict Ω) :=
    integrable_finsetSum _ fun j _ => hf i j
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j

private lemma time_transfer (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) :
    (∫ p in Ω, u p * fderiv ℝ (fun q => a q * φ q) p τ ∂ν) =
      -∫ p in Ω, a p * fderiv ℝ u p τ * φ p ∂ν := by
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn ho (hu.of_le (by simp))
    ((local_test ho ha hp hs).of_le (by simp)) hc.mul_left
    (tsupport_mul_subset_right.trans hs) τ]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

private lemma chart_transfer (ho : IsOpen Ω) {ρ : F} {A : Fin n → Fin n → F}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) :
    (∫ p in Ω, u p * nativeChartHeatDual ρ A φ p ∂ν) =
      -∫ p in Ω, nativeChartHeatResidual ρ A u p * φ p ∂ν := by
  let L := fun i j (p : P) => u p * fderiv ℝ (fun q => A i j q * fderiv ℝ φ q (e j)) p (e i)
  let R := fun i j (p : P) => fderiv ℝ (fun q => A i j q * fderiv ℝ u q (e i)) p (e j) * φ p
  have hl (i j) : Integrable (L i j) ((ν).restrict Ω) := by
    obtain ⟨hf, hf'⟩ := test_flux ho (hA i j) hp hs (e i) (e j)
    exact local_integrable ho hu hf (hc.of_isClosed_subset (isClosed_tsupport _) hf')
      (hf'.trans hs)
  have hr (i j) : Integrable (R i j) ((ν).restrict Ω) :=
    local_integrable ho (inside_deriv ho ((hA i j).mul (inside_deriv ho hu (e i))) (e j))
      hp hc hs
  obtain ⟨hli, hle⟩ := chart_sum L hl
  obtain ⟨hri, hre⟩ := chart_sum R hr
  have hsum : (∫ p in Ω, ∑ i, ∑ j, L i j p ∂ν) = ∫ p in Ω, ∑ i, ∑ j, R i j p ∂ν := by
    rw [hle, hre]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      flux_transfer ho (hA i j) hp hc hs hu (e i) (e j)
  have ht := local_integrable ho hu (test_deriv (local_test ho hρ hp hs) τ)
    (hc.mul_left.fderiv_apply ℝ τ)
    ((tsupport_fderiv_apply_subset ℝ τ).trans (tsupport_mul_subset_right.trans hs))
  have ht' := local_integrable ho (hρ.mul (inside_deriv ho hu τ)) hp hc hs
  simp only [nativeChartHeatDual, nativeChartHeatResidual, mul_add, sub_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [integral_add ht hli, integral_sub ht' hri, time_transfer ho hρ hp hc hs hu, hsum]
  ring

/-- Transfer derivatives inside the open cylinder, using only compact tests there. -/
theorem native_chart_heat_dual (Ω : Set P) : nativeChartHeatDualContract Ω := by
  intro ho ρ A hρ hA φ hp hc hs
  have hf (i j : Fin n) := test_flux ho (hA i j) hp hs (e i) (e j)
  refine ⟨(test_deriv (local_test ho hρ hp hs) τ).add
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hf i j).1), ?_,
    fun _ hu => chart_transfer ho hρ hA hp hc hs hu⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro p h
  by_contra hx
  apply h
  have ht : tsupport (fun p => fderiv ℝ (fun q => ρ q * φ q) p τ) ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ τ).trans tsupport_mul_subset_right
  unfold nativeChartHeatDual
  rw [image_eq_zero_of_notMem_tsupport (mt (@ht p) hx), zero_add]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    image_eq_zero_of_notMem_tsupport (f := fun y =>
      fderiv ℝ (fun q => A i j q * fderiv ℝ φ q (e j)) y (e i)) (mt (@(hf i j).2 p) hx)

end DifferentialGeometry.PDE.RicciFlow
end
