/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts

/-! # Interior energy from the compact square identity -/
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

/-- A single constant works for every function obeying the tested energy identity.
Uniform ellipticity is needed only on the chosen outer cylinder. -/
def nativeChartHeatGradientContract (Ω : Set P) : Prop :=
  IsOpen Ω → ∀ V : Set P, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
    ∀ (ρ : F) (A : Fin n → Fin n → F) (δ : ℝ), 0 < δ →
      ContDiffOn ℝ ∞ ρ Ω → (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) →
      (∀ p ∈ Ω, ∀ ξ : Fin n → ℝ, δ * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A i j p * ξ i * ξ j) →
      ∃ C : ℝ, 0 < C ∧ ∀ w : F, ContDiffOn ℝ ∞ w Ω → IntegrableOn (fun p => w p ^ 2) Ω ν →
        (∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p in Ω, w p ^ 2 * nativeChartHeatDual ρ A φ p ∂ν) =
            2 * ∫ p in Ω, (∑ i, ∑ j, A i j p * fderiv ℝ w p (e i) *
              fderiv ℝ w p (e j)) * φ p ∂ν) →
        ∀ i, (∫ p in V, (fderiv ℝ w p (e i)) ^ 2 ∂ν) ≤ C * ∫ p in Ω, w p ^ 2 ∂ν

open private inside_deriv local_integrable from
  RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual

variable {Ω V : Set (ℝ × EuclideanSpace ℝ (Fin n))}

private lemma chart_plateau (ho : IsOpen Ω) (hc : IsCompact (closure V))
    (hs : closure V ⊆ Ω) :
    ∃ φ : F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      (∀ x, 0 ≤ φ x) ∧ ∀ x ∈ V, φ x = 1 := by
  obtain ⟨U, hu, hvu, hus, huc⟩ := exists_open_between_and_isCompact_closure hc ho hs
  obtain ⟨φ, hp, hr, he, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu isClosed_closure hvu
  have hts : tsupport φ = closure U := by rw [tsupport, he]
  refine ⟨φ, hp, ?_, hts ▸ hus, fun x => (hr (mem_range_self x)).1,
    fun x hx => (h1 x).mp (subset_closure hx)⟩
  change IsCompact (tsupport φ)
  rwa [hts]

private lemma test_bound {d ψ : F} (hi : IntegrableOn (fun p => d p ^ 2) Ω ν)
    (hψ : Continuous ψ) {B : ℝ} (hb : ∀ p, ‖ψ p‖ ≤ B) :
    (∫ p in Ω, d p ^ 2 * ψ p ∂ν) ≤ B * ∫ p in Ω, d p ^ 2 ∂ν := by
  rw [← integral_const_mul]
  exact integral_mono (hi.mul_bdd hψ.aestronglyMeasurable (ae_of_all _ hb)) (hi.const_mul B)
    fun p => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb p)) (sq_nonneg _)

private lemma tested_lower (ho : IsOpen Ω) (hv : IsOpen V) (hc : IsCompact (closure V))
    (hs : closure V ⊆ Ω) {δ : ℝ} {G D φ : F}
    (hi : IntegrableOn (fun p => G p * φ p) Ω ν) (hd : ContinuousOn D Ω)
    (hg : ∀ p ∈ Ω, 0 ≤ G p) (hδ : ∀ p ∈ Ω, δ * (D p) ^ 2 ≤ G p)
    (hp : ∀ p, 0 ≤ φ p) (h1 : ∀ p ∈ V, φ p = 1) :
    δ * (∫ p in V, (D p) ^ 2 ∂ν) ≤ ∫ p in Ω, G p * φ p ∂ν := by
  have hle : (ν).restrict V ≤ (ν).restrict Ω :=
    Measure.restrict_mono (subset_closure.trans hs) le_rfl
  have hi' : IntegrableOn (fun p => D p ^ 2) V ν :=
    (((hd.mono hs).pow 2).integrableOn_compact hc).mono_set subset_closure
  rw [← integral_const_mul]
  refine le_trans (integral_mono_ae (hi'.const_mul δ) (Integrable.mono_measure hi hle) ?_)
    (integral_mono_measure hle ?_ hi)
  · filter_upwards [ae_restrict_mem hv.measurableSet] with p h
    rw [h1 p h, mul_one]
    exact hδ p (hs (subset_closure h))
  filter_upwards [ae_restrict_mem ho.measurableSet] with p h
  exact mul_nonneg (hg p h) (hp p)

/-- A single positive cutoff tests every spatial component of every difference. -/
theorem native_chart_heat_gradient (Ω : Set P) : nativeChartHeatGradientContract Ω := by
  intro ho V hv hc hs ρ A δ hδ hρ hA hco
  obtain ⟨φ, hφ, hφc, hφs, hp, h1⟩ := chart_plateau ho hc hs
  obtain ⟨hq, hqs, _⟩ := native_chart_heat_dual Ω ho ρ A hρ hA φ hφ hφc hφs
  have hqc : HasCompactSupport (nativeChartHeatDual ρ A φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) hqs
  obtain ⟨B, hB⟩ := hqc.exists_bound_of_continuous hq.continuous
  let L := |B| + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L / (2 * δ), by positivity, ?_⟩
  intro w hw hi he i
  let D := fun k (p : P) => fderiv ℝ w p (e k)
  let G := fun p => ∑ j, ∑ k, A j k p * D j p * D k p
  have hd (k : Fin n) : ContDiffOn ℝ ∞ (D k) Ω := inside_deriv ho hw (e k)
  have hg : ContDiffOn ℝ ∞ G Ω := ContDiffOn.sum fun j _ =>
    ContDiffOn.sum fun k _ => ((hA j k).mul (hd j)).mul (hd k)
  have hlo (p : P) (h : p ∈ Ω) : δ * (D i p) ^ 2 ≤ G p :=
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k => (D k p) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)) hδ.le).trans
      (hco p h (fun k => D k p))
  have hn (p : P) (h : p ∈ Ω) : 0 ≤ G p :=
    (mul_nonneg hδ.le (sq_nonneg _)).trans (hlo p h)
  have hl := tested_lower ho hv hc hs (local_integrable ho hg hφ hφc hφs)
    (hd i).continuousOn hn hlo hp h1
  have hu := test_bound hi hq.continuous (B := L)
    (fun p => (hB p).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))
  rw [he φ hφ hφc hφs] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < 2 * δ), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)).trans hu

end DifferentialGeometry.PDE.RicciFlow
end
