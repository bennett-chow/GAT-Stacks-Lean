/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakMaximumPrinciple

/-! Weak comparison for ordered scalar forcing and canonical zero-trace difference. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Ordered scalar forcing compares actual weak sub/supersolutions with equal
Sobolev trace; no pointwise boundary attainment is required. -/
theorem ae_le_of_weak_forcing_order
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω) {u v f h : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    (htrace : MemH01 (fun x => u x - v x) Ω)
    (hf : MemLp f 2 (volume.restrict Ω)) (hh : MemLp h 2 (volume.restrict Ω))
    (hfh : f ≤ᵐ[volume.restrict Ω] h)
    (hsub : ∀ φ, MemH01 φ Ω → ∀ hφ : MemW1pWitness 2 φ Ω,
      (∀ x, 0 ≤ φ x) → bilinFormOfCoeff A hu hφ ≤ ∫ x in Ω, f x * φ x)
    (hsuper : ∀ φ, MemH01 φ Ω → ∀ hφ : MemW1pWitness 2 φ Ω,
      (∀ x, 0 ≤ φ x) → (∫ x in Ω, h x * φ x) ≤ bilinFormOfCoeff A hv hφ) :
    u ≤ᵐ[volume.restrict Ω] v := by
  let hw := hu.add (hv.smul (-1))
  let hw' : MemW1pWitness 2 (fun x => u x - v x) Ω :=
    { memLp := by simpa only [sub_eq_add_neg, neg_one_mul] using hw.memLp
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := hw.weakGrad_component_memLp
      isWeakGrad := by simpa only [sub_eq_add_neg, neg_one_mul] using hw.isWeakGrad }
  have hdiff : IsSubsolution A (fun x => u x - v x) := by
    refine ⟨hw'.memW1p, ?_⟩
    intro hz φ hφ0 hφ hφpos
    rw [bilinFormOfCoeff_eq_left hΩ A hz hw' hφ]
    have hsplit : bilinFormOfCoeff A hw' hφ =
        bilinFormOfCoeff A hu hφ - bilinFormOfCoeff A hv hφ := by
      change bilinFormOfCoeff A hw hφ = _
      rw [bilinFormOfCoeff_add_left, bilinFormOfCoeff_smul_left]
      ring
    rw [hsplit]
    have hInt : (∫ x in Ω, f x * φ x) ≤ ∫ x in Ω, h x * φ x := by
      apply integral_mono_ae (hf.integrable_mul hφ.memLp) (hh.integrable_mul hφ.memLp)
      filter_upwards [hfh] with x hx
      exact mul_le_mul_of_nonneg_right hx (hφpos x)
    have h1 := hsub φ hφ0 hφ hφpos
    have h2 := hsuper φ hφ0 hφ hφpos
    linarith
  filter_upwards [hdiff.ae_le_zero_of_memH01 hd hΩ hΩb htrace] with x hx
  exact sub_nonpos.mp hx

/-- Continuous interior representatives satisfy the same comparison at every
interior point; no regularity of the domain boundary is imposed. -/
theorem le_on_of_weak_forcing_order
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω) {u v f h : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    (huc : ContinuousOn u Ω) (hvc : ContinuousOn v Ω)
    (htrace : MemH01 (fun x => u x - v x) Ω)
    (hf : MemLp f 2 (volume.restrict Ω)) (hh : MemLp h 2 (volume.restrict Ω))
    (hfh : f ≤ᵐ[volume.restrict Ω] h)
    (hsub : ∀ φ, MemH01 φ Ω → ∀ hφ : MemW1pWitness 2 φ Ω,
      (∀ x, 0 ≤ φ x) → bilinFormOfCoeff A hu hφ ≤ ∫ x in Ω, f x * φ x)
    (hsuper : ∀ φ, MemH01 φ Ω → ∀ hφ : MemW1pWitness 2 φ Ω,
      (∀ x, 0 ≤ φ x) → (∫ x in Ω, h x * φ x) ≤ bilinFormOfCoeff A hv hφ) :
    ∀ x ∈ Ω, u x ≤ v x := by
  have hle := ae_le_of_weak_forcing_order hd hΩ hΩb A hu hv htrace hf hh hfh hsub hsuper
  have hmax : (fun x => max (u x) (v x)) =ᵐ[volume.restrict Ω] v :=
    hle.mono fun x hx => max_eq_right hx
  have heq := Measure.eqOn_open_of_ae_eq hmax hΩ (huc.sup hvc) hvc
  intro x hx
  exact max_eq_right_iff.mp (heq hx)
end DeGiorgi
