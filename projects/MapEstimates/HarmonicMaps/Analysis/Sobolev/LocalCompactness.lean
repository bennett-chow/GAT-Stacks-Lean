/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CountableCompactness
import HarmonicMaps.Analysis.Sobolev.LocalEnergyMeasures

/-!
# Local Sobolev compactness with a global Radon defect

One subsequence, one global map, and two global locally finite regular measures
are extracted from actual locally H¹ maps with local map and energy bounds.
Convergence and decomposition are stated on every compact continuous test.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(1), snapshot
`received-2026-10-23`. This treats a sequence available on every exhaustion ball.
For blow-ups available on a given ball only eventually, a tail-domain adapter
is still required. No stationarity of the limit is claimed.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Local H¹ bounds on an exhausting nested ball family give one subsequence,
one global map, and a nonnegative global Radon defect. Local input sequences
may differ on finite initial segments before agreeing with the common raw sequence. -/
theorem exists_subsequence_locally_weakH1_energy_defect_of_eventually_eq [NeZero d]
    (b : ℕ → E) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hmono : Monotone (fun j => Metric.ball (b j) (r j)))
    (hcover : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ Metric.ball (b j) (r j))
    {us : ℕ → E → T} {vs : ℕ → ℕ → E → T}
    (hsame : ∀ j, vs j =ᶠ[atTop] us)
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => vs j i x a) (Metric.ball (b j) (r j)))
    (A Λ : ℕ → ℝ)
    (hA : ∀ j i, (∫ x in Metric.ball (b j) (r j), ‖vs j i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i, (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), vs j i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (μ ν : Measure E),
      StrictMono s ∧ (∀ᵐ x ∂volume, v x ∈ K) ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j, ∃ hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (hus j (s i) a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball (b j) (r j) →
          Tendsto (fun i => ∫ x in Metric.ball (b j) (r j),
            weakEnergyDensity (hus j (s i)) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball (b j) (r j),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν := by
  have hpoint : ∀ x : E, ∃ j, x ∈ Metric.ball (b j) (r j) := by
    intro x
    obtain ⟨j, hj⟩ := hcover {x} isCompact_singleton
    exact ⟨j, hj (mem_singleton x)⟩
  obtain ⟨s, v, hs, hvK, hall⟩ :=
    exists_subsequence_energy_defect_on_countable_cover_of_eventually_eq
    b r hr hpoint hsame hus A Λ hA hΛ hK himage
  choose hv μs νs hvm hL2 hweak hμ hdefect hmass hsupp using hall
  have hagree (i j : ℕ) (_hij : i ≤ j) : ∀ᶠ k in atTop,
      vs i (s k) =ᵐ[volume.restrict (Metric.ball (b i) (r i))] vs j (s k) := by
    filter_upwards [(hsame i).comp_tendsto hs.tendsto_atTop,
      (hsame j).comp_tendsto hs.tendsto_atTop] with k hi hj
    exact Eventually.of_forall fun x => congrFun (hi.trans hj.symm) x
  obtain ⟨μ, ν, hmreg, hmfin, hnreg, hnfin, htests⟩ :=
    exists_regular_energy_defect_of_compatible_local_limits (fun j => Metric.ball (b j) (r j))
      (fun _ => Metric.isOpen_ball) hmono hcover (fun j i => hus j (s i))
      hv hagree μs νs hμ hdefect
  exact ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin,
    fun j => ⟨hv j, hvm j, hL2 j, hweak j, htests j⟩⟩

/-- Local H¹ bounds on an exhausting nested ball family give one subsequence,
one global map, and a nonnegative global Radon defect. -/
theorem exists_subsequence_locally_weakH1_energy_defect [NeZero d]
    (b : ℕ → E) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hmono : Monotone (fun j => Metric.ball (b j) (r j)))
    (hcover : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ Metric.ball (b j) (r j))
    {us : ℕ → E → T}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball (b j) (r j)))
    (A Λ : ℕ → ℝ)
    (hA : ∀ j i, (∫ x in Metric.ball (b j) (r j), ‖us i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i, (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (μ ν : Measure E),
      StrictMono s ∧ (∀ᵐ x ∂volume, v x ∈ K) ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j, ∃ hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (hus j (s i) a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball (b j) (r j) →
          Tendsto (fun i => ∫ x in Metric.ball (b j) (r j),
            weakEnergyDensity (hus j (s i)) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball (b j) (r j),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν := by
  exact exists_subsequence_locally_weakH1_energy_defect_of_eventually_eq
    b r hr hmono hcover (us := us) (vs := fun _ => us)
    (fun _ => Filter.EventuallyEq.refl _ _) hus A Λ hA hΛ hK himage

end DeGiorgi
