/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialTangentCompactness
import HarmonicMaps.Analysis.Sobolev.TangentEnergyHomogeneity
import HarmonicMaps.Analysis.Sobolev.HomogeneousEnergyDefect

/-!
# Homogeneous tangent pairs of stationary Euclidean Sobolev maps

One subsequence yields a radially invariant target-valued tangent map, a global
homogeneous total energy measure, and a nonnegative homogeneous Radon defect.
The proof never assumes stationarity of the weak limit or global finite energy.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(1)--(3),
snapshot `received-2026-10-23`, for Euclidean source domains in dimension at least two.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Stationary Euclidean blow-ups admit one subsequence with a radial tangent-map
representative, homogeneous total energy, and a homogeneous nonnegative Radon defect. -/
theorem IsDomainStationary.exists_homogeneous_tangent_energy_pair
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
      (∀ φ : C_c(E, ℝ), ∀ t : ℝ, 0 < t →
        (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ) ∧
      (∀ φ : C_c(E, ℝ), ∀ t : ℝ, 0 < t →
        (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν) ∧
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
  obtain ⟨s, v, μ, ν, hs, hvK, hvscale, hmreg, hmfin, hnreg, hnfin, hall⟩ :=
    h.exists_radial_tangent_energy_pair hd hΩ b hρ hball r hr hlim hK hKb himage
  let := hmfin
  have hkeep := hall
  choose N hv htail hmv hL2 hweak henergy using hall
  have hμ (φ : E → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
      (t : ℝ) (ht : 0 < t) :
      (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ := by
    apply h.integral_comp_smul_tangent_energy hd hΩ b hρ hball
      (fun i => hr (s i)) (hlim.comp hs.tendsto_atTop) ?_ hφ hφc ht
    intro j
    exact ⟨N j, htail j, fun ψ hψ => (henergy j ψ hψ).1⟩
  have hν (φ : C_c(E, ℝ)) (t : ℝ) (ht : 0 < t) :
      (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν :=
    integral_comp_smul_energy_defect_of_radial_map hv
      (fun t ht => Eventually.of_forall (hvscale t ht)) hμ
      (fun j ψ hψ => (henergy j ψ hψ).2) φ.continuous φ.hasCompactSupport ht
  exact ⟨s, v, μ, ν, hs, hvK, hvscale, hmreg, hmfin, hnreg, hnfin,
    fun φ => hμ φ φ.continuous φ.hasCompactSupport, hν, hkeep⟩
end DeGiorgi
