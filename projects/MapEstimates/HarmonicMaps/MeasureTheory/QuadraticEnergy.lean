/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Lp.QuadraticLowerSemicontinuity
import DifferentialGeometry.Topology.Order.LiminfSum

/-!
# Lower semicontinuity of finite-family quadratic energies

A bounded measurable nonnegative quadratic form, evaluated on finitely many
weakly convergent L² fields, gives a lower-semicontinuous total energy.
This shared engine supports both weighted Dirichlet and directional energies.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace MeasureTheory
variable {P X ι : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

/-- Finite sums of nonnegative bounded quadratic energies are weakly lower semicontinuous. -/
theorem integral_sum_quadratic_le_liminf_of_weak
    (B : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hB : AEStronglyMeasurable B μ)
    {C : ℝ} (hBC : ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
    (hpos : ∀ᵐ x ∂μ, ∀ z, 0 ≤ B x z z)
    (u : ℕ → ι → Lp X 2 μ) (v : ι → Lp X 2 μ)
    (hu : ∀ a (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun i => F (u i a)) atTop (𝓝 (F (v a)))) :
    (∫ x, ∑ a, B x (v a x) (v a x) ∂μ) ≤
      liminf (fun i => ∫ x, ∑ a, B x (u i a x) (u i a x) ∂μ) atTop := by
  have hi (z : Lp X 2 μ) : Integrable (fun x => B x (z x) (z x)) μ :=
    integrable_bilinear_of_apply_aestronglyMeasurable B
      (fun z w => (hB.apply_continuousLinearMap z).apply_continuousLinearMap w)
      hBC (Lp.memLp z) (Lp.memLp z)
  let q (a : ι) (i : ℕ) := ∫ x, B x (u i a x) (u i a x) ∂μ
  have hlo (a : ι) : IsBoundedUnder (· ≥ ·) atTop (q a) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ i in atTop, 0 ≤ q a i
    apply Eventually.of_forall
    intro i
    exact integral_nonneg_of_ae (hpos.mono fun x hx => hx _)
  have hhi (a : ι) : IsBoundedUnder (· ≤ ·) atTop (q a) := by
    obtain ⟨D, hD⟩ := isBoundedUnder_integral_quadratic_of_weak (fun _ => B)
      (fun _ z w => (hB.apply_continuousLinearMap z).apply_continuousLinearMap w)
      (Eventually.of_forall fun _ => hBC) (fun i => u i a) (v a) (hu a)
    refine ⟨D, ?_⟩
    change ∀ᶠ i in atTop, q a i ≤ D
    change ∀ᶠ i in atTop, ‖q a i‖ ≤ D at hD
    filter_upwards [hD] with i hi
    exact (le_abs_self (q a i)).trans (by simpa only [Real.norm_eq_abs] using hi)
  have hlsc (a : ι) : (∫ x, B x (v a x) (v a x) ∂μ) ≤ liminf (q a) atTop :=
    integral_quadratic_le_liminf_of_weak_of_ae_tendsto (fun _ => B) B
      (fun _ => hB) C (fun _ => hBC)
      (Eventually.of_forall fun _ => tendsto_const_nhds) (fun _ => hpos)
      (fun i => u i a) (v a) (hu a)
  have hsum := sum_liminf_le Finset.univ q (fun a _ => hlo a) (fun a _ => hhi a)
  have heqsum : (∑ a, q a) = (fun i => ∑ a, q a i) := by
    funext i
    exact Finset.sum_apply i Finset.univ q
  rw [heqsum] at hsum
  simpa only [integral_finsetSum _ (fun a _ => hi (v a)),
    integral_finsetSum _ (fun a _ => hi (u _ a))] using
      (Finset.sum_le_sum fun a _ => hlsc a).trans hsum
end MeasureTheory
