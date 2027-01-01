/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureDefect
import Mathlib.MeasureTheory.Function.LpSpace.Complete


/-!
# Literal tangent pairs of actual Sobolev blow-ups

A tangent pair retains one sequence of radii, local weak H¹ convergence,
and the same total energy and defect measures. Strong local L² convergence
provides the map part of this definition through its natural constructor.

Source: Chow--Jiang--Naber, Chapter1 `d:tangent_pair`,
complete working book V111.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- A tangent pair arises from one positive shrinking sequence of actual
blowups, weak H¹ convergence on every bounded ball, and the same nonnegative
Radon defect in the local energy-measure decomposition. -/
def IsTangentPairAt (u : E → T) (b : E) (v : E → T) (ν : Measure E) : Prop :=
  ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
  ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
    ∃ μ : Measure E, μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ j : ℕ, ∃ (N : ℕ)
        (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball 0 ((j : ℝ) + 1)))
        (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
          (Metric.ball 0 ((j : ℝ) + 1))),
        (∀ F : Lp T 2 (volume.restrict (Metric.ball (0 : E) ((j : ℝ) + 1))) →L[ℝ] ℝ,
          Tendsto (fun i => F ((MemLp.of_eval_piLp (fun a => (htail i a).memLp)).toLp
            (fun x => u (b + r (i + N) • x)))) atTop
              (𝓝 (F ((MemLp.of_eval_piLp (fun a => (hv a).memLp)).toLp v)))) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
          Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν


/-- The actual strong local L² convergence supplied by compactness implies the
weak value convergence in the literal tangent-pair definition. -/
theorem isTangentPairAt_of_strong_local_limits
    {u v : E → T} (b : E) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hlim : Tendsto r atTop (𝓝 0)) (μ ν : Measure E)
    (hmreg : μ.Regular) (hmfin : IsFiniteMeasureOnCompacts μ)
    (hnreg : ν.Regular) (hnfin : IsFiniteMeasureOnCompacts ν)
    (hlocal : ∀ j : ℕ, ∃ (N : ℕ)
      (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball 0 ((j : ℝ) + 1)))
      (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
        (Metric.ball 0 ((j : ℝ) + 1))),
      Tendsto (fun i => eLpNorm (fun x => u (b + r i • x) - v x) 2
        (volume.restrict (Metric.ball (0 : E) ((j : ℝ) + 1)))) atTop (𝓝 0) ∧
      (∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧
      ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
        Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1),
          weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
        (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1),
          weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν) :
    IsTangentPairAt u b v ν := by
  refine ⟨hnreg, hnfin, r, hr, hlim, μ, hmreg, hmfin, ?_⟩
  intro j
  obtain ⟨N, hv, htail, hL2, hweak, henergy⟩ := hlocal j
  refine ⟨N, hv, htail, ?_, hweak, henergy⟩
  intro F
  have ht := hL2.comp (tendsto_add_atTop_nat N)
  have hp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop)
    (fun i x => u (b + r (i + N) • x))
    (fun i => MemLp.of_eval_piLp (fun a => (htail i a).memLp)) v
    (MemLp.of_eval_piLp (fun a => (hv a).memLp))).mpr ht
  exact (F.continuous.tendsto _).comp hp

end DeGiorgi
end

section
/-!
# Measurability of the actual tangent map

The literal tangent-pair definition already supplies local Sobolev witnesses
on an exhausting sequence of balls. Their measurability gives measurability
of the same map class on the whole source.
-/
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

theorem IsTangentPairAt.aemeasurable {u v : E → T} {b : E} {ν : Measure E}
    (h : IsTangentPairAt u b v ν) : AEMeasurable v volume := by
  obtain ⟨_, _, _, _, _, _, _, _, hlocal⟩ := h
  have hcover : (⋃ j : ℕ, ball (0 : E) ((j : ℝ) + 1)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    refine ⟨j, ?_⟩
    simpa only [mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  have hv : AEStronglyMeasurable v volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcover,
      aestronglyMeasurable_iUnion_iff]
    intro j
    obtain ⟨_, hw, _, _, _, _⟩ := hlocal j
    exact (MemLp.of_eval_piLp (fun a => (hw a).memLp)).aestronglyMeasurable
  exact hv.aemeasurable

end DeGiorgi
end

end
