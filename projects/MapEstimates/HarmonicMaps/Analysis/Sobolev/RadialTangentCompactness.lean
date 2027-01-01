/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentCompactness
import HarmonicMaps.Analysis.Sobolev.BlowupWeakLimits
import HarmonicMaps.Analysis.Sobolev.RadialRepresentatives

/-!
# Radial representatives of actual tangent pairs

The single compactness subsequence yields an everywhere target-valued, radially
invariant representative. Replacing the map on a null set preserves the actual
local Sobolev witnesses, strong map convergence, weak gradient convergence, and
nonnegative energy-defect decomposition. The defect's homogeneity is a separate
conclusion; no stationarity of the limiting map is asserted.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(1)--(2),
snapshot `received-2026-10-23`, for Euclidean source domains.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Actual stationary blow-ups have a radially invariant tangent-map representative
and a global nonnegative Radon energy defect along one subsequence. -/
theorem IsDomainStationary.exists_radial_tangent_energy_pair
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (b : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (μ ν : Measure E),
      StrictMono s ∧ (∀ x, v x ∈ K) ∧
      (∀ t : ℝ, 0 < t → ∀ x, v (t • x) = v x) ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j : ℕ, ∃ (N : ℕ)
        (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball 0 ((j : ℝ) + 1)))
        (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (s (i + N)) • x) a)
          (Metric.ball 0 ((j : ℝ) + 1))),
        MemLp v 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) ∧
        Tendsto (fun i => eLpNorm (fun x => u (b + r (s i) • x) - v x) 2
          (volume.restrict (Metric.ball 0 ((j : ℝ) + 1)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
          Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, hlocal⟩ :=
    h.exists_tangent_energy_pair hΩ b hρ hball r hr hlim hK hKb himage
  choose N hv htail hmv hL2 hweak henergy using hlocal
  have hrad (j : ℕ) : ∀ᵐ x ∂volume.restrict (Metric.ball 0 ((j : ℝ) + 1)),
      weakDifferential (hv j) x x = 0 :=
    h.weakDifferential_radial_ae_eq_zero_of_blowup_limit hd hΩ b hρ hball
      (fun i => hr (s (i + N j)))
      (hlim.comp (hs.tendsto_atTop.comp (tendsto_add_atTop_nat (N j))))
      (by positivity) (htail j) (hv j) (hweak j)
  obtain ⟨w, hwv, hwK, hwscale⟩ :=
    exists_radial_representative_of_weakDifferential_eq_zero hv hrad hvK
  refine ⟨s, w, μ, ν, hs, hwK, hwscale, hmreg, hmfin, hnreg, hnfin, ?_⟩
  intro j
  have he : v =ᵐ[volume.restrict (Metric.ball 0 ((j : ℝ) + 1))] w :=
    hwv.symm.filter_mono (ae_mono Measure.restrict_le_self)
  let hw (a : Fin n) : MemW1pWitness 2 (fun x => w x a)
      (Metric.ball 0 ((j : ℝ) + 1)) :=
    (hv j a).congr (he.mono fun _ hx => congrArg (fun y => y a) hx)
  refine ⟨N j, hw, htail j, MemLp.of_eval_piLp (fun a => (hw a).memLp), ?_, ?_, ?_⟩
  · apply (hL2 j).congr'
    apply Eventually.of_forall
    intro i
    apply eLpNorm_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · exact hweak j
  · exact henergy j
end DeGiorgi
