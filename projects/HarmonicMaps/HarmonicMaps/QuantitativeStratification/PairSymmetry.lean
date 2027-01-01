/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.HomogeneousMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import HarmonicMaps.MeasureTheory.DilationRepresentative

/-!
# Symmetry of a map class and its defect measure

One representative realizes every translation in the specified plane and
every positive dilation. Smooth compact tests express the measure symmetries.

Source: Chow--Jiang--Naber, Chapter1 `d:symmetry`,
complete working book V111.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Symmetry of a map class and a locally finite measure, with one representative
for all map identities and the manuscript's smooth compact measure tests. -/
def IsSymmetricPairOn (P : Submodule ℝ E) (v : E → T) (ν : Measure E) : Prop :=
  IsFiniteMeasureOnCompacts ν ∧
  ∃ w : E → T, w =ᵐ[volume] v ∧
    (∀ t : ℝ, 0 < t → ∀ x, w (t • x) = w x) ∧
    (∀ a ∈ P, ∀ x, w (x + a) = w x) ∧
    (∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ x ∂ν) =
        t ^ ((d : ℝ) - 2) * ∫ x, φ (t • x) ∂ν) ∧
    ∀ a ∈ P, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ (x + a) ∂ν) = ∫ x, φ x ∂ν

/-- A symmetric pair admits a plane of the displayed dimension. -/
def IsSymmetricPair (k : ℕ) (v : E → T) (ν : Measure E) : Prop :=
  ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧ IsSymmetricPairOn P v ν

end DeGiorgi
end


open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Pointwise map symmetries and the same locally finite measure's continuous
compact-test scaling and translation pushforward identities supply precisely
the manuscript's pair symmetry on the specified plane. -/
theorem isSymmetricPairOn_of_pointwise_and_measure_invariance
    (P : Submodule ℝ E) (v : E → T) (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν]
    (hvdil : ∀ t : ℝ, 0 < t → ∀ x, v (t • x) = v x)
    (hvtrans : ∀ a ∈ P, ∀ x, v (x + a) = v x)
    (hνhom : ∀ φ : C_c(E, ℝ), ∀ t : ℝ, 0 < t →
      (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν)
    (hνtrans : ∀ a ∈ P, Measure.map (fun x => x - a) ν = ν) :
    IsSymmetricPairOn P v ν := by
  refine ⟨inferInstance, v, Filter.EventuallyEq.rfl, hvdil, hvtrans, ?_, ?_⟩
  · intro φ hφ hc t ht
    let ψ : C_c(E, ℝ) := ⟨⟨φ, hφ.continuous⟩, hc⟩
    have hh := hνhom ψ t ht
    change (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν at hh
    rw [hh, ← mul_assoc, ← Real.rpow_add ht]
    have he : (d : ℝ) - 2 + (2 - (d : ℝ)) = 0 := by ring
    rw [he, Real.rpow_zero, one_mul]
  · intro a ha φ hφ hc
    have hm := hνtrans (-a) (P.neg_mem ha)
    have hi := integral_map (μ := ν) (φ := fun x : E => x - (-a))
      (f := φ) (by fun_prop) hφ.continuous.aestronglyMeasurable
    rw [hm] at hi
    simpa only [sub_neg_eq_add] using hi.symm

end DeGiorgi

end

section
/-!
# Restriction and sums of symmetry planes for the same pair

The sum construction keeps the same map class and defect measure. A measurable
map class has one representative for all translations in the sum and all
positive dilations, even when the two given planes use different representatives.
This is an algebraic input to common-plane uniqueness, not its existence proof.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Restrict the same pair's symmetry to a smaller plane. -/
theorem IsSymmetricPairOn.mono {P Q : Submodule ℝ E} {v : E → T} {ν : Measure E}
    (hQ : IsSymmetricPairOn Q v ν) (hPQ : P ≤ Q) : IsSymmetricPairOn P v ν := by
  obtain ⟨hν, w, hw, hdil, htrans, hhom, hmtrans⟩ := hQ
  exact ⟨hν, w, hw, hdil, fun a ha => htrans a (hPQ ha), hhom,
    fun a ha => hmtrans a (hPQ ha)⟩

/-- The map class, not just its selected representative, is invariant under
one fixed translation from its symmetry plane. -/
theorem IsSymmetricPairOn.comp_add_ae_eq {P : Submodule ℝ E} {v : E → T}
    {ν : Measure E} (h : IsSymmetricPairOn P v ν) {a : E} (ha : a ∈ P) :
    (fun x => v (a + x)) =ᵐ[volume] v := by
  obtain ⟨_, w, hw, _, htrans, _, _⟩ := h
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae hw,
    hw] with x hax hx
  have he : w (a + x) = w x := by
    simpa only [add_comm a] using htrans a ha x
  exact hax.symm.trans (he.trans hx)

/-- Positive dilation invariance passes to the same map class. -/
theorem IsSymmetricPairOn.comp_smul_ae_eq {P : Submodule ℝ E} {v : E → T}
    {ν : Measure E} (h : IsSymmetricPairOn P v ν) {t : ℝ} (ht : 0 < t) :
    (fun x => v (t • x)) =ᵐ[volume] v := by
  obtain ⟨_, w, hw, hdil, _, _, _⟩ := h
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume ht.ne').ae hw,
    hw] with x htx hx
  exact htx.symm.trans ((hdil t ht x).trans hx)

/-- The same map class has one target-valued representative realizing all
translations in the given plane and all positive dilations simultaneously. -/
theorem IsSymmetricPairOn.exists_representative_mem
    {P : Submodule ℝ E} {v : E → T} {ν : Measure E}
    (hsym : IsSymmetricPairOn P v ν) (hv : AEMeasurable v volume)
    {K : Set T} (hvK : ∀ᵐ x ∂volume, v x ∈ K) :
    ∃ w : E → T, w =ᵐ[volume] v ∧ (∀ x, w x ∈ K) ∧
      (∀ t : ℝ, 0 < t → ∀ x, w (t • x) = w x) ∧
      ∀ a ∈ P, ∀ x, w (x + a) = w x := by
  obtain ⟨w, hw, hwK, hwtrans, hwdil⟩ :=
    MeasureTheory.exists_translation_dilation_invariant_representative hv P
      (fun _ ha => hsym.comp_add_ae_eq ha) (fun _ ht => hsym.comp_smul_ae_eq ht) hvK
  exact ⟨w, hw, hwK, hwdil, fun a ha x => by
    simpa only [add_comm a] using hwtrans a ha x⟩

/-- Two symmetry planes for a measurable map class and its SAME defect measure
combine into their sum, with a single joint representative. -/
theorem IsSymmetricPairOn.sup {P Q : Submodule ℝ E} {v : E → T} {ν : Measure E}
    (hP : IsSymmetricPairOn P v ν) (hQ : IsSymmetricPairOn Q v ν)
    (hv : AEMeasurable v volume) : IsSymmetricPairOn (P ⊔ Q) v ν := by
  classical
  have htrans : ∀ a ∈ P ⊔ Q, (fun x => v (a + x)) =ᵐ[volume] v := by
    intro a ha
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
    filter_upwards [(measurePreserving_add_left volume q).quasiMeasurePreserving.ae
      (hP.comp_add_ae_eq hp), hQ.comp_add_ae_eq hq] with x hpx hqx
    simpa only [add_assoc] using hpx.trans hqx
  obtain ⟨w, hw, _, hwtrans, hwdil⟩ :=
    MeasureTheory.exists_translation_dilation_invariant_representative hv (P ⊔ Q)
      htrans (fun _ ht => hP.comp_smul_ae_eq ht)
      (Eventually.of_forall (fun x => mem_univ (v x)))
  obtain ⟨hν, _, _, _, _, hhom, hmP⟩ := hP
  obtain ⟨_, _, _, _, _, _, hmQ⟩ := hQ
  refine ⟨hν, w, hw, hwdil, ?_, hhom, ?_⟩
  · intro a ha x
    simpa only [add_comm a] using hwtrans a ha x
  · intro a ha φ hφ hc
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ (x + q)) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hψc : HasCompactSupport (fun x => φ (x + q)) :=
      hc.comp_homeomorph (Homeomorph.addRight q)
    have hh := hmP p hp (fun x => φ (x + q)) hψ hψc
    have hhq := hmQ q hq φ hφ hc
    simpa only [add_assoc] using hh.trans hhq

end DeGiorgi
end

end
