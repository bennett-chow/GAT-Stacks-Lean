/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.ProjectionEnergyContinuity
import HarmonicMaps.QuantitativeStratification.TangentialEnergyMeasure

/-!
# Passing varying planes through actual tangential energy measures

An operator-norm projection gap controls the difference
of actual tangential energy densities with sharp constant one. Weak total-energy
convergence supplies the bounded mass needed to replace convergent planes by
their limit. The maps and their target dimensions may vary freely.
-/

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Changing the source plane changes tangential energy by at most the actual
projection gap times the total Dirichlet density. -/
theorem abs_weakTangentialEnergyDensity_sub_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (P Q : Submodule ℝ E) (x : E) :
    |weakTangentialEnergyDensity hu P x - weakTangentialEnergyDensity hu Q x| ≤
      ‖P.starProjection - Q.starProjection‖ * weakEnergyDensity hu x := by
  rw [weakTangentialEnergyDensity_eq_sum_norm_starProjection_weakGrad,
    weakTangentialEnergyDensity_eq_sum_norm_starProjection_weakGrad,
    weakEnergyDensity_eq_sum_norm_weakGrad, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    P.abs_norm_starProjection_sq_sub_le Q ((hu a).weakGrad x))

/-- Bounded continuous tests of the actual plane energy measures obey the same
projection-gap estimate, with no regularity or convergence assumption on the map. -/
theorem norm_integral_weakTangentialEnergyMeasure_sub_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (P Q : Submodule ℝ E) (f : E →ᵇ ℝ) :
    ‖(∫ x, f x ∂(weakTangentialEnergyMeasure hu P : Measure E)) -
        ∫ x, f x ∂(weakTangentialEnergyMeasure hu Q : Measure E)‖ ≤
      ‖P.starProjection - Q.starProjection‖ * ‖f‖ *
        ∫ x in Ω, weakEnergyDensity hu x := by
  have hi (L : Submodule ℝ E) : IntegrableOn
      (fun x => weakTangentialEnergyDensity hu L x * f x) Ω :=
    (integrable_weakTangentialEnergyDensity hu L).mul_bdd
      f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm)
  rw [integral_weakTangentialEnergyMeasure, integral_weakTangentialEnergyMeasure,
    ← integral_sub (hi P) (hi Q)]
  calc
    _ ≤ ∫ x in Ω, ‖weakTangentialEnergyDensity hu P x * f x -
        weakTangentialEnergyDensity hu Q x * f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, (‖P.starProjection - Q.starProjection‖ * ‖f‖) *
        weakEnergyDensity hu x := by
      apply integral_mono_ae ((hi P).sub (hi Q)).norm
        ((integrable_weakEnergyDensity hu).const_mul _)
      apply Eventually.of_forall
      intro x
      change ‖weakTangentialEnergyDensity hu P x * f x -
        weakTangentialEnergyDensity hu Q x * f x‖ ≤ _
      rw [← sub_mul, norm_mul, Real.norm_eq_abs]
      have hh := mul_le_mul (abs_weakTangentialEnergyDensity_sub_le hu P Q x)
        (f.norm_coe_le_norm x) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (weakEnergyDensity_nonneg hu x))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
    _ = _ := integral_const_mul _ _

/-- Actual tangential weak limits are unchanged when varying planes converge to
the fixed plane in projection norm. A convergent total energy measure supplies
all needed mass control, including for varying target dimensions. -/
theorem tendsto_weakTangentialEnergyMeasure_of_tendsto_starProjection
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (Ps : ℕ → Submodule ℝ E) (P : Submodule ℝ E)
    (hP : Tendsto (fun i => (Ps i).starProjection) atTop (𝓝 P.starProjection))
    (hν : Tendsto (fun i => weakTangentialEnergyMeasure (hus i) P) atTop (𝓝 ν)) :
    Tendsto (fun i => weakTangentialEnergyMeasure (hus i) (Ps i)) atTop (𝓝 ν) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he : Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x) atTop
      (𝓝 ((μ : Measure E).real univ)) := by
    simpa only [integral_weakEnergyMeasure, BoundedContinuousFunction.coe_one,
      Pi.one_apply, mul_one, integral_const, smul_eq_mul, weakEnergyMeasure_real_univ] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (1 : E →ᵇ ℝ)
  have hg : Tendsto (fun i => ‖(Ps i).starProjection - P.starProjection‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => P.starProjection) atTop (𝓝 P.starProjection) :=
      tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hP.sub hc).norm
  have hz := squeeze_zero_norm (fun i =>
    norm_integral_weakTangentialEnergyMeasure_sub_le (hus i) (Ps i) P f)
    (by simpa only [zero_mul] using (hg.mul_const ‖f‖).mul he)
  have hf := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  simpa only [sub_add_cancel, zero_add] using hz.add hf

end DeGiorgi
