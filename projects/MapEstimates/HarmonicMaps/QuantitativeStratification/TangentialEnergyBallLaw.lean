/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.TangentialEnergyMeasure
import HarmonicMaps.Analysis.Sobolev.DirectionalEnergyCenter
import DifferentialGeometry.Topology.Compactness.CountableSubsequence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Open-ball laws and center equality for actual tangential energy limits

The source plane is fixed, while target dimensions may vary. A
finite orthonormal basis is used only inside the proof. Directional weak limits
are obtained on one further subsequence by actual compactness, not supplied as
assumptions. Their sum is identified with the given tangential weak limit by
uniqueness. The previously proved directional open-ball laws can then be summed.

Center equality below keeps the measured plane distinct from the plane of
vanishing tangential energy. It extracts the same finite-basis limits internally.

The scaling endpoint includes the open source ball B_R. It says nothing about mass on
the boundary sphere, and is not full homogeneity of the tangential measure.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem tangential_basis_directional_subsequence
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hΩb : Bornology.IsBounded Ω) (C : ℝ≥0)
    (hmass : ∀ i, (weakEnergyMeasure (hus i)).mass ≤ C)
    (L : Submodule ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ νs : ι → FiniteMeasure E,
      ∀ j, Tendsto (fun i => weakDirectionalEnergyMeasure (hus (σ i)) (b j : E))
        atTop (𝓝 (νs j)) := by
  classical
  have hdom (i : ℕ) (j : ι) :
      (weakDirectionalEnergyMeasure (hus i) (b j : E) : Measure E) ≤
        (weakEnergyMeasure (hus i) : Measure E) := by
    have hb : ‖(b j : E)‖ = 1 := b.norm_eq_one j
    simpa only [hb, one_pow, ENNReal.ofReal_one, one_smul] using
      weakDirectionalEnergyMeasure_le_smul_weakEnergyMeasure (hus i) (b j : E)
  obtain ⟨σ, hσ, hs⟩ := exists_subseq_tendsto_of_countable_coordinatewise_subseq
    (fun i j => weakDirectionalEnergyMeasure (hus i) (b j : E)) (by
      intro j τ _
      have hmassj (i : ℕ) :
          (weakDirectionalEnergyMeasure (hus (τ i)) (b j : E)).mass ≤ C := by
        apply le_trans _ (hmass (τ i))
        change ((weakDirectionalEnergyMeasure (hus (τ i)) (b j : E) : Measure E)
          univ).toNNReal ≤ ((weakEnergyMeasure (hus (τ i)) : Measure E) univ).toNNReal
        exact ENNReal.toNNReal_mono (measure_ne_top _ _) (hdom (τ i) j univ)
      have hsupp (i : ℕ) :
          weakDirectionalEnergyMeasure (hus (τ i)) (b j : E) (closure Ω)ᶜ = 0 := by
        apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
        have ht : (weakEnergyMeasure (hus (τ i)) : Measure E) (closure Ω)ᶜ = 0 :=
          (FiniteMeasure.null_iff_toMeasure_null _ _).mp
            (weakEnergyMeasure_compl_eq_zero (hus (τ i))
              isClosed_closure.measurableSet subset_closure)
        exact le_antisymm ((hdom (τ i) j _).trans_eq ht) bot_le
      obtain ⟨ν, _, _, ρ, hρ, hν⟩ :=
        FiniteMeasure.exists_subsequence_tendsto_of_isCompact
          (fun i => weakDirectionalEnergyMeasure (hus (τ i)) (b j : E))
          C hmassj hΩb.isCompact_closure hsupp
      exact ⟨ρ, hρ, ν, hν⟩)
  choose νs hνs using hs
  exact ⟨σ, hσ, νs, hνs⟩

private theorem tangential_measureReal_sum {ι : Type*} [Fintype ι]
    (νs : ι → FiniteMeasure E) (S : Set E) :
    ((∑ j, νs j : FiniteMeasure E) : Measure E).real S =
      ∑ j, (νs j : Measure E).real S := by
  classical
  rw [FiniteMeasure.toMeasure_sum]
  simp only [Measure.real, Measure.finsetSum_apply]
  exact ENNReal.toReal_sum fun j _ => measure_ne_top _ _

/-- A weak limit of actual tangential energy on one fixed source plane has the
centered open-ball power law, including the open endpoint t=R. The target spaces
may vary. No interior vanishing, boundary-nullity, or scaling premise is assumed. -/
theorem measureReal_ball_tangential_energy_limit_eq
    {R : ℝ} {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (ball 0 R))
    (hstationary : ∀ i, IsDomainStationary (hus i))
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (L : Submodule ℝ E)
    (hν : Tendsto (fun i => weakTangentialEnergyMeasure (hus i) L) atTop (𝓝 ν))
    (hrad : Tendsto (fun i => ∫ x in ball (0 : E) R,
      ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htR : t ≤ R) :
    (ν : Measure E).real (ball 0 s) =
      (s / t) ^ ((d : ℝ) - 2) * (ν : Measure E).real (ball 0 t) := by
  classical
  obtain ⟨C, hC⟩ := hμ.mass.bddAbove_range
  let b := stdOrthonormalBasis ℝ L
  obtain ⟨σ, hσ, νs, hνs⟩ := tangential_basis_directional_subsequence
    hus isBounded_ball C (fun i => hC ⟨i, rfl⟩) L b
  have hsum : Tendsto
      (fun i => ∑ j, weakDirectionalEnergyMeasure (hus (σ i)) (b j : E)) atTop
      (𝓝 (∑ j, νs j)) :=
    tendsto_finsetSum _ fun j _ => hνs j
  have htang : Tendsto (fun i => weakTangentialEnergyMeasure (hus (σ i)) L) atTop
      (𝓝 (∑ j, νs j)) := by
    simpa only [weakTangentialEnergyMeasure_eq_sum_directional (b := b)] using hsum
  have he : ν = ∑ j, νs j :=
    tendsto_nhds_unique (hν.comp hσ.tendsto_atTop) htang
  have hlaw (j : Fin (Module.finrank ℝ L)) :
      (νs j : Measure E).real (ball 0 s) =
        (s / t) ^ ((d : ℝ) - 2) * (νs j : Measure E).real (ball 0 t) := by
    exact measureReal_ball_directional_energy_limit_eq
      (fun i => hus (σ i)) (fun i => hstationary (σ i))
      (hμ.comp hσ.tendsto_atTop) (b j : E) (hνs j)
      (hrad.comp hσ.tendsto_atTop) hs hst htR
  rw [he, tangential_measureReal_sum, tangential_measureReal_sum]
  simp_rw [hlaw]
  exact (Finset.mul_sum ..).symm

end DeGiorgi

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual tangential-energy limit on any fixed plane Q gives equal mass
to admissible open balls whose centers differ in a plane L of vanishing actual
tangential energy. Only radial error about the first center is required. -/
theorem measureReal_ball_tangential_energy_limit_center_eq
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (Q : Submodule ℝ E)
    (hν : Tendsto (fun i => weakTangentialEnergyMeasure (hus i) Q) atTop (𝓝 ν))
    (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      atTop (𝓝 0))
    (a b : E) (hab : b - a ∈ L)
    (hrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y (y - a)‖ ^ 2)
      atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, ball (a + t • (b - a)) r ⊆ Ω) :
    (ν : Measure E).real (ball b r) = (ν : Measure E).real (ball a r) := by
  classical
  obtain ⟨C, hC⟩ := hμ.mass.bddAbove_range
  let frame := stdOrthonormalBasis ℝ Q
  obtain ⟨σ, hσ, νs, hνs⟩ := tangential_basis_directional_subsequence
    hus hΩb C (fun i => hC ⟨i, rfl⟩) Q frame
  have hsum : Tendsto
      (fun i => ∑ j, weakDirectionalEnergyMeasure (hus (σ i)) (frame j : E)) atTop
      (𝓝 (∑ j, νs j)) :=
    tendsto_finsetSum _ fun j _ => hνs j
  have htang : Tendsto (fun i => weakTangentialEnergyMeasure (hus (σ i)) Q) atTop
      (𝓝 (∑ j, νs j)) := by
    simpa only [weakTangentialEnergyMeasure_eq_sum_directional (b := frame)] using hsum
  have he : ν = ∑ j, νs j :=
    tendsto_nhds_unique (hν.comp hσ.tendsto_atTop) htang
  have hcenter (j : Fin (Module.finrank ℝ Q)) :
      (νs j : Measure E).real (ball b r) = (νs j : Measure E).real (ball a r) := by
    exact measureReal_ball_directional_energy_limit_center_eq
      (fun i => hus (σ i)) (fun i => hs (σ i)) hΩ hΩb
      (hμ.comp hσ.tendsto_atTop) (frame j : E) (hνs j) L
      (htan.comp hσ.tendsto_atTop) a b hab
      (hrad.comp hσ.tendsto_atTop) hr hballs
  rw [he, tangential_measureReal_sum, tangential_measureReal_sum]
  exact Finset.sum_congr rfl fun j _ => hcenter j

end DeGiorgi
