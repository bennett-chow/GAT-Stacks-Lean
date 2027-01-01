/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.LocalCompactness

/-!
# Sobolev and energy compactness on eventually available domains

Each exhaustion ball may become available at its own index N_j. Finite initial
segments are filled with the first available map on that ball before the joint
diagonal extraction. The final map converges along one subsequence; the local
weak-gradient and energy conclusions use tails of that same subsequence.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(1), snapshot
`received-2026-10-23`. This closes the expanding-domain compactness adapter,
conditional on the actual local H¹ and energy bounds for the given sequence.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

private theorem gradLp_index_eq {Ω : Set E} {N : ℕ} {us : ℕ → E → T}
    (hus : ∀ i, N ≤ i → ∀ a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (hij : i = j) (a : Fin n) :
    gradLpOfWitness (hus i hi a) = gradLpOfWitness (hus j hj a) := by
  subst j
  rfl

private theorem energy_index_eq {Ω : Set E} {N : ℕ} {us : ℕ → E → T}
    (hus : ∀ i, N ≤ i → ∀ a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (hij : i = j) (x : E) :
    weakEnergyDensity (hus i hi) x = weakEnergyDensity (hus j hj) x := by
  subst j
  rfl

/-- Local bounds needed only eventually on each exhaustion ball yield one
subsequence, one locally Sobolev map, and a global nonnegative Radon defect.
The local weak-gradient and energy convergences use tails of the same subsequence. -/
theorem exists_subsequence_locally_weakH1_energy_defect_of_eventual_domains [NeZero d]
    (b : ℕ → E) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hmono : Monotone (fun j => Metric.ball (b j) (r j)))
    (hcover : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ Metric.ball (b j) (r j))
    (N : ℕ → ℕ) {us : ℕ → E → T}
    (hus : ∀ j i, N j ≤ i → ∀ a,
      MemW1pWitness 2 (fun x => us i x a) (Metric.ball (b j) (r j)))
    (A Λ : ℕ → ℝ)
    (hA : ∀ j i, N j ≤ i → (∫ x in Metric.ball (b j) (r j), ‖us i x‖ ^ 2) ≤ A j)
    (hΛ : ∀ j i (hi : N j ≤ i),
      (∫ x in Metric.ball (b j) (r j), weakEnergyDensity (hus j i hi) x) ≤ Λ j)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ j i, N j ≤ i →
      ∀ᵐ x ∂volume.restrict (Metric.ball (b j) (r j)), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (μ ν : Measure E),
      StrictMono s ∧ (∀ᵐ x ∂volume, v x ∈ K) ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j, ∃ (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball (b j) (r j)))
        (htail : ∀ i a,
          MemW1pWitness 2 (fun x => us (s (i + N j)) x a) (Metric.ball (b j) (r j))),
        MemLp v 2 (volume.restrict (Metric.ball (b j) (r j))) ∧
        Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
          (volume.restrict (Metric.ball (b j) (r j)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball (b j) (r j))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball (b j) (r j) →
          Tendsto (fun i => ∫ x in Metric.ball (b j) (r j),
            weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball (b j) (r j),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν := by
  let vs (j i : ℕ) : E → T := us (max i (N j))
  let hvs (j i : ℕ) (a : Fin n) :
      MemW1pWitness 2 (fun x => vs j i x a) (Metric.ball (b j) (r j)) :=
    hus j (max i (N j)) (le_max_right _ _) a
  have hsame (j : ℕ) : vs j =ᶠ[atTop] us := by
    filter_upwards [eventually_ge_atTop (N j)] with i hi
    exact congrArg us (max_eq_left hi)
  obtain ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, hall⟩ :=
    exists_subsequence_locally_weakH1_energy_defect_of_eventually_eq
      b r hr hmono hcover hsame hvs A Λ
      (fun j i => hA j (max i (N j)) (le_max_right _ _))
      (fun j i => hΛ j (max i (N j)) (le_max_right _ _)) hK
      (fun j i => himage j (max i (N j)) (le_max_right _ _))
  refine ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, ?_⟩
  intro j
  obtain ⟨hv, hvm, hL2, hweak, htests⟩ := hall j
  have hindex (i : ℕ) : N j ≤ s (i + N j) :=
    (Nat.le_add_left (N j) i).trans (hs.id_le (i + N j))
  let htail (i : ℕ) (a : Fin n) :
      MemW1pWitness 2 (fun x => us (s (i + N j)) x a) (Metric.ball (b j) (r j)) :=
    hus j (s (i + N j)) (hindex i) a
  have hgrad (i : ℕ) (a : Fin n) :
      gradLpOfWitness (hvs j (s (i + N j)) a) = gradLpOfWitness (htail i a) := by
    exact gradLp_index_eq (hus j) (le_max_right _ _) (hindex i)
      (max_eq_left (hindex i)) a
  have henergy (i : ℕ) (x : E) :
      weakEnergyDensity (hvs j (s (i + N j))) x = weakEnergyDensity (htail i) x := by
    exact energy_index_eq (hus j) (le_max_right _ _) (hindex i)
      (max_eq_left (hindex i)) x
  refine ⟨hv, htail, hvm, hL2, ?_, ?_⟩
  · intro a F
    simpa only [Function.comp_def, hgrad] using
      (hweak a F).comp (tendsto_add_atTop_nat (N j))
  · intro φ hφ
    obtain ⟨hlim, hdefect⟩ := htests φ hφ
    refine ⟨?_, hdefect⟩
    simpa only [Function.comp_def, henergy] using
      hlim.comp (tendsto_add_atTop_nat (N j))
end DeGiorgi
