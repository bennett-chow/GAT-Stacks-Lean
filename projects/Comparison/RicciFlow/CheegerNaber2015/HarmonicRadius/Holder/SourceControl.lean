/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.FrozenCoefficients

/-! # The normalized divergence tends to zero on every compact set -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem abs_partial_le_modelBasis {u : E → ℝ} {x : E} {J : ℝ} (hD : ‖fderiv ℝ u x‖ ≤ J)
    (i : I) : |partialDeriv i u x| ≤ J * modelBasisBound n :=
  ((fderiv ℝ u x).le_opNorm (modelBasis n i)).trans
    (mul_le_mul hD (modelBasis_norm_bounds i).1 (norm_nonneg _) ((norm_nonneg _).trans hD))

theorem exists_bound_rescaled_divergence {a : ℕ → I → I → E → ℝ} {u : ℕ → E → ℝ}
    {U : Set E} (hU : IsOpen U) (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (ha : ∀ s i j, ContDiffOn ℝ ∞ (a s i j) U) {L : ℝ≥0}
    (hL : ∀ s i j, LipschitzOnWith L (a s i j) U)
    {J P : ℝ} (hJ : ∀ s x, ‖fderiv ℝ (u s) x‖ ≤ J)
    (hdiv : ∀ s, ∀ x ∈ U, |coordinateDiv (coordinateFlux (a s) (u s)) x| ≤ P) :
    ∃ C : ℝ, ∀ s x z (r q : ℝ), 0 < r → 0 < q → zoom x r z ∈ U →
      |coordinateDiv (coordinateFlux (fun i j => a s i j ∘ zoom x r)
        (firstJetBlowup (u s) x r q)) z| ≤ (q * r) * C := by
  let T := (L * modelBasisBound n) * (J * modelBasisBound n)
  refine ⟨P + ∑ _i : I, ∑ _j : I, T, ?_⟩
  intro s x z r q hr hq hz
  rw [rescaled_flux_divergence hU (hu s) (ha s) x z hr.ne' q hz,
    abs_mul, abs_of_pos (mul_pos hq hr)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hq hr).le
  apply (abs_sub _ _).trans
  refine add_le_add (hdiv s _ hz) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul]
  exact mul_le_mul (abs_partial_le_modelBasis
    (norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hz) (hL s i j)) i)
    (abs_partial_le_modelBasis (hJ s x) j) (abs_nonneg _)
    (mul_nonneg L.coe_nonneg (modelBasisBound_pos n).le)

theorem tendstoUniformlyOn_zero_of_vanishing_bound {X : Type*} {K : Set X}
    {f : ℕ → X → ℝ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ᶠ s in atTop, ∀ x ∈ K, |f s x| ≤ η s) :
    TendstoUniformlyOn f (fun _ => 0) atTop K := by
  intro v hv
  obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_iff.mp hv
  filter_upwards [h, hη.eventually_lt_const hε] with s hs hε' x hx
  apply hball
  change dist 0 (f s x) < ε
  simpa only [dist_zero_left, Real.norm_eq_abs] using (hs x hx).trans_lt hε'

end DifferentialGeometry.HarmonicRadius
