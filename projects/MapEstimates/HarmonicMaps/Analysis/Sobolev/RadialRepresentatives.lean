/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialWeakDerivative
import HarmonicMaps.MeasureTheory.DilationRepresentative

/-!
# Radially invariant representatives of locally Sobolev maps

Zero radial weak derivative first gives a.e. invariance for each dilation. The
measure-theoretic ray construction then produces one everywhere invariant
representative in the prescribed target, without any stationarity hypothesis.
-/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- A locally H¹ map with zero radial weak derivative admits a radially invariant
representative taking values everywhere in its almost-everywhere target. -/
theorem exists_radial_representative_of_weakDifferential_eq_zero
    {v : E → T} (hv : ∀ j : ℕ, ∀ a, MemW1pWitness 2 (fun x => v x a)
      (Metric.ball 0 ((j : ℝ) + 1)))
    (hrad : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (Metric.ball 0 ((j : ℝ) + 1)),
      weakDifferential (hv j) x x = 0)
    {K : Set T} (hK : ∀ᵐ x ∂volume, v x ∈ K) :
    ∃ w : E → T, w =ᵐ[volume] v ∧ (∀ x, w x ∈ K) ∧
      ∀ r : ℝ, 0 < r → ∀ x, w (r • x) = w x := by
  have hcover : (⋃ j : ℕ, Metric.ball (0 : E) ((j : ℝ) + 1)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    refine ⟨j, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  have hm : AEStronglyMeasurable v volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcover,
      aestronglyMeasurable_iUnion_iff]
    exact fun j => (MemLp.of_eval_piLp fun a => (hv j a).memLp).aestronglyMeasurable
  exact exists_dilation_invariant_representative hm.aemeasurable
    (fun _ hr => comp_smul_ae_eq_of_locally_radial_eq_zero hv hrad hr) hK
end DeGiorgi
