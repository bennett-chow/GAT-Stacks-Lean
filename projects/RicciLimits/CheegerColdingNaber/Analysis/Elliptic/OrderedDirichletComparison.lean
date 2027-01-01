/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.WeakOrderedDatum

/-! Weak upper bounds from genuinely ordered Sobolev boundary data. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Ordered actual H1 boundary data and L2 scalar forcing compare produced
weak solutions through canonical zero-trace differences, without pointwise
boundary regularity. Both inequalities allow arbitrary weak sub/supersolutions. -/
theorem ae_le_of_ordered_data_and_forcing
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω) {u v u₀ v₀ f h : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    (hu₀ : MemW1pWitness 2 u₀ Ω) (hv₀ : MemW1pWitness 2 v₀ Ω)
    (hut : MemH01 (fun x => u x - u₀ x) Ω)
    (hvt : MemH01 (fun x => v x - v₀ x) Ω)
    (hdata : u₀ ≤ᵐ[volume.restrict Ω] v₀)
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
  let hd₀ := hu₀.add (hv₀.smul (-1))
  let hd' : MemW1pWitness 2 (fun x => u₀ x - v₀ x) Ω :=
    { memLp := by simpa only [sub_eq_add_neg, neg_one_mul] using hd₀.memLp
      weakGrad := hd₀.weakGrad
      weakGrad_component_memLp := hd₀.weakGrad_component_memLp
      isWeakGrad := by simpa only [sub_eq_add_neg, neg_one_mul] using hd₀.isWeakGrad }
  have htrace : MemH01 (fun x => (u x - v x) - (u₀ x - v₀ x)) Ω := by
    have heq : (fun x => (u x - u₀ x) - (v x - v₀ x)) =
        (fun x => (u x - v x) - (u₀ x - v₀ x)) := by funext x; ring
    rw [← heq]
    exact hut.sub hvt
  have hdatum : ∀ᵐ x ∂volume.restrict Ω, u₀ x - v₀ x ≤ 0 :=
    hdata.mono fun _ hx => sub_nonpos.mpr hx
  filter_upwards [hdiff.ae_le_of_datum_le hd hΩ hΩb hd' htrace hdatum] with x hx
  exact sub_nonpos.mp hx

end DeGiorgi
