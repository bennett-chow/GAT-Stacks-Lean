/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual
import OriginalHeatReferenceLimitSources

/-! # The exact square identity for local heat differences -/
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

/-- With the same coefficients, testing the difference and its square retains
the full local spatial energy. No symmetry of the coefficient array is needed. -/
def nativeChartHeatSquareContract (Ω : Set P) : Prop :=
  IsOpen Ω → ∀ (ρ : F) (A : Fin n → Fin n → F),
    ContDiffOn ℝ ∞ ρ Ω → (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) →
    ∀ u v : F, ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
      (∀ p ∈ Ω, nativeChartHeatResidual ρ A u p = 0) →
      (∀ p ∈ Ω, nativeChartHeatResidual ρ A v p = 0) →
      let w := fun p => u p - v p
      (∀ p ∈ Ω, nativeChartHeatResidual ρ A w p = 0) ∧
      ∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p in Ω, u p * nativeChartHeatDual ρ A φ p ∂ν) = 0 ∧
        (∫ p in Ω, w p ^ 2 * nativeChartHeatDual ρ A φ p ∂ν) =
          2 * ∫ p in Ω, (∑ i, ∑ j, A i j p * fderiv ℝ w p (e i) *
            fderiv ℝ w p (e j)) * φ p ∂ν

open private inside_deriv from RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual

variable {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
variable {u v a : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

private lemma diff_here (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {p : P} (h : p ∈ Ω) : DifferentiableAt ℝ u p :=
  (hu.contDiffAt (ho.mem_nhds h)).differentiableAt (by simp)

private lemma flux_sub (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) {p : P} (h : p ∈ Ω) (z y : P) :
    fderiv ℝ (fun q => a q * fderiv ℝ (fun r => u r - v r) q z) p y =
      fderiv ℝ (fun q => a q * fderiv ℝ u q z) p y -
        fderiv ℝ (fun q => a q * fderiv ℝ v q z) p y := by
  have he : (fun q => a q * fderiv ℝ (fun r => u r - v r) q z) =ᶠ[𝓝 p]
      fun q => a q * fderiv ℝ u q z - a q * fderiv ℝ v q z := by
    filter_upwards [ho.mem_nhds h] with q hq
    rw [fderiv_fun_sub (diff_here ho hu hq) (diff_here ho hv hq),
      sub_apply, mul_sub]
  rw [he.fderiv_eq, fderiv_fun_sub (diff_here ho (ha.mul (inside_deriv ho hu z)) h)
    (diff_here ho (ha.mul (inside_deriv ho hv z)) h), sub_apply]

private lemma flux_square (ho : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) {p : P} (h : p ∈ Ω) (z y : P) :
    fderiv ℝ (fun q => a q * fderiv ℝ (fun r => u r * u r) q z) p y =
      2 * u p * fderiv ℝ (fun q => a q * fderiv ℝ u q z) p y +
        2 * (a p * fderiv ℝ u p z * fderiv ℝ u p y) := by
  let G := fun q => a q * fderiv ℝ u q z
  have hg : DifferentiableAt ℝ G p := diff_here ho (ha.mul (inside_deriv ho hu z)) h
  have he : (fun q => a q * fderiv ℝ (fun r => u r * u r) q z) =ᶠ[𝓝 p]
      fun q => (u q + u q) * G q := by
    filter_upwards [ho.mem_nhds h] with q hq
    rw [fderiv_fun_mul (diff_here ho hu hq) (diff_here ho hu hq)]
    simp only [G, add_apply, smul_apply, smul_eq_mul]
    ring
  have hd := diff_here ho hu h
  have hd2 : DifferentiableAt ℝ (fun q => u q + u q) p := hd.add hd
  rw [he.fderiv_eq, fderiv_fun_mul hd2 hg, fderiv_fun_add hd hd]
  simp only [G, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma heat_square_rate (ho : IsOpen Ω) {ρ : F} {A : Fin n → Fin n → F}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {p : P} (hp : p ∈ Ω) (he : nativeChartHeatResidual ρ A u p = 0) :
    nativeChartHeatResidual ρ A (fun q => u q * u q) p =
      -(2 * ∑ i, ∑ j, A i j p * fderiv ℝ u p (e i) * fderiv ℝ u p (e j)) := by
  have hd := diff_here ho hu hp
  unfold nativeChartHeatResidual at he ⊢
  rw [fderiv_fun_mul hd hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    flux_square ho (hA _ _) hu hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← sub_eq_zero.mp he]
  ring

/-- The heat difference obeys the same equation and its square detects the energy. -/
theorem native_chart_heat_square (Ω : Set P) : nativeChartHeatSquareContract Ω := by
  intro ho ρ A hρ hA u v hu hv h₁ h₂ w
  have hw : ContDiffOn ℝ ∞ w Ω := hu.sub hv
  have he (p : P) (hp : p ∈ Ω) : nativeChartHeatResidual ρ A w p = 0 := by
    have h := congrArg₂ (· - ·) (h₁ p hp) (h₂ p hp)
    unfold w nativeChartHeatResidual
    rw [fderiv_fun_sub (diff_here ho hu hp) (diff_here ho hv hp), sub_apply]
    simp only [flux_sub ho (hA _ _) hu hv hp, Finset.sum_sub_distrib]
    unfold nativeChartHeatResidual at h
    linarith only [h]
  refine ⟨he, ?_⟩
  intro φ hφ hc hs
  obtain ⟨_, _, htrans⟩ := native_chart_heat_dual Ω ho ρ A hρ hA φ hφ hc hs
  constructor
  · rw [htrans u hu]
    have hz : (∫ p in Ω, nativeChartHeatResidual ρ A u p * φ p ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
      rw [h₁ p hp, zero_mul]
      rfl
    rw [hz, neg_zero]
  simp only [sq]
  rw [htrans _ (hw.mul hw), ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
  rw [heat_square_rate ho hA hw hp (he p hp), neg_mul, neg_neg, mul_assoc]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_heat_square))

end DifferentialGeometry.PDE.RicciFlow
end
