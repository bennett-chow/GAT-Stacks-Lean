/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.StoppingRadius
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.QuantitativeStratification.Symmetry

/-!
# Actual stationary-map stopping witnesses

All source-admissible symmetry balls are retained. No fixed upper symmetry
window replaces the manuscript condition. The fixed candidate center set D
supplies energy-ball admissibility through the cap R, while radial monotonicity
is derived from the actual stationary regularized energy.

Source: Chow--Jiang--Naber, corrected working v43, Chapter9.tex, construction preceding
`l:annular_decomp:Step1`. Only strict-query witnesses and the Lipschitz cutoff
are asserted; endpoint witnesses and fallback-plane admissibility are separate.
-/
open Set Metric
open scoped NNReal
noncomputable section

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A candidate center has persistent symmetry and nonsymmetry at every
source-admissible scale above half the candidate radius, and high energy at
that radius. The center set D is independent of the candidate radius. -/
def annularGoodRadius
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (D : Set E) (k : ℕ) (δ ε Λ : ℝ) (z : E) (r : ℝ) : Prop :=
  z ∈ D ∧
    (∀ σ : ℝ, r / 2 ≤ σ → ball z σ ⊆ Ω →
      IsQuantitativelySymmetric hu k δ z σ ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ) ∧
    Λ - δ ≤ regularizedDirichletEnergy hu z r

/-- The actual Chapter9 threshold, with an explicit cap and genuine witnesses
in open half-radius balls. The cap itself is not a goodness certificate. -/
def annularStoppingRadius
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (D : Set E) (k : ℕ) (δ ε Λ R : ℝ) (x : E) : ℝ :=
  Metric.truncatedWitnessRadius (1 / 2) R (annularGoodRadius hu D k δ ε Λ) x

/-- Increasing the candidate radius restricts the universal symmetry scales
and preserves the energy lower bound by stationary monotonicity. -/
theorem IsDomainStationary.monotoneOn_annularGoodRadius
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {R : ℝ} (hD : ∀ z ∈ D, ball z R ⊆ Ω)
    (k : ℕ) (δ ε Λ : ℝ) (z : E) :
    MonotoneOn (annularGoodRadius hu D k δ ε Λ z) (Ioc 0 R) := by
  intro q hq r hr hqr hgood
  refine ⟨hgood.1, ?_, ?_⟩
  · intro σ hrσ hσΩ
    exact hgood.2.1 σ (by linarith only [hqr, hrσ]) hσΩ
  · exact hgood.2.2.trans
      ((h.monotoneOn_regularizedDirichletEnergy hΩ hΩb z (hD z hgood.1)) hq hr hqr)

/-- The actual weak-map cutoff is 2-Lipschitz, including empty good-radius
sets and the cap fallback. No minimizing witness is assumed. -/
theorem IsDomainStationary.lipschitzWith_annularStoppingRadius
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {R : ℝ} (hR : 0 ≤ R) (hD : ∀ z ∈ D, ball z R ⊆ Ω)
    (k : ℕ) (δ ε Λ : ℝ) :
    LipschitzWith 2 (annularStoppingRadius hu D k δ ε Λ R) := by
  have hLip := Metric.lipschitzWith_truncatedWitnessRadius (1 / 2)
    (by norm_num : (0 : ℝ≥0) < 1 / 2) hR (annularGoodRadius hu D k δ ε Λ)
    (h.monotoneOn_annularGoodRadius hΩ hΩb hD k δ ε Λ)
  change LipschitzWith 2
    (Metric.truncatedWitnessRadius (1 / 2) R (annularGoodRadius hu D k δ ε Λ))
  convert hLip using 1
  norm_num

/-- A strict query below the cap has one genuine center satisfying the full
source-admissible symmetry window and the actual energy bound at the requested
radius. Neither a radial monotonicity hypothesis nor an endpoint witness is
passed by the caller. -/
theorem IsDomainStationary.exists_annular_witness_of_stoppingRadius_lt
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {R : ℝ} (hD : ∀ z ∈ D, ball z R ⊆ Ω)
    (k : ℕ) (δ ε Λ : ℝ) {x : E} {r : ℝ}
    (hcr : annularStoppingRadius hu D k δ ε Λ R x < r) (hrR : r ≤ R) :
    ∃ z ∈ D, dist z x < r / 2 ∧
      (∀ σ : ℝ, r / 2 ≤ σ → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ) ∧
      Λ - δ ≤ regularizedDirichletEnergy hu z r := by
  obtain ⟨z, hz, hgood⟩ := Metric.exists_witness_of_truncatedWitnessRadius_lt
    (1 / 2) R (annularGoodRadius hu D k δ ε Λ)
    (h.monotoneOn_annularGoodRadius hΩ hΩb hD k δ ε Λ) hcr hrR
  refine ⟨z, hgood.1, ?_, hgood.2.1, hgood.2.2⟩
  simpa [div_eq_mul_inv, mul_comm] using hz

end DeGiorgi
