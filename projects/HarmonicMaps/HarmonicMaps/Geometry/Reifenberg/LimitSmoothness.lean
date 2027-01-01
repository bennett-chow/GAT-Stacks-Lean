/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitStopping
import HarmonicMaps.Geometry.Reifenberg.Parametrization
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Local smoothness of the actual stopped limit

For the same Euclidean parametrization `limitMap ∘ a`, a positive stopping
scale at an actual image in the original unit ball gives local equality with
one smooth finite-stage composition. The neighborhood is obtained by continuity;
no quantitative radius in parameter space is claimed. No coordinate origin is
changed, no new image is chosen, and no smoothness of the cutoff function is
assumed.

The proof uses only the basic graph smallness bound. It does not use the
quadratic distortion smallness, Dini integrability, a limiting derivative
estimate, or the false stopping-scale-plane regularity clause from the source.
The finite lower distance bound also proves injectivity of the differential
of this same map. These qualitative conclusions do not supply quantitative C²
bounds, graphicality over `L X (c X)`, or graphicality on the whole stopped ball.
-/
open Set Metric Filter
open scoped NNReal Topology ContDiff
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem exists_eventuallyEq_limitMap_comp_finiteMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {P : Type*} [TopologicalSpace P]
    (p : P → L 0 ((c 0 + 2) / 2)) {u : P} (hp : ContinuousAt p u)
    (hx : d.limitMap hF (p u) ∈ ball (0 : E) 1)
    (hc : 0 < c (d.limitMap hF (p u))) :
    ∃ n : ℕ, (fun v => d.limitMap hF (p v)) =ᶠ[𝓝 u]
      (fun v => d.finiteMap hF n (p v)) := by
  let X := d.limitMap hF (p u)
  have ht : Tendsto (fun n : ℕ => 2 * (1 / 1000 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1)).const_mul 2
  have hscale : ∀ᶠ n : ℕ in atTop, 2 * (1 / 1000 : ℝ) ^ n < c X / 4 :=
    (tendsto_order.1 ht).2 (c X / 4) (by dsimp only [X]; positivity)
  have hnear : ∀ᶠ n : ℕ in atTop, d.finiteMap hF n (p u) ∈ ball X (c X / 20) :=
    (d.finiteMap_tendsto_limitMap hF hsmall (p u)).eventually
      (ball_mem_nhds X (by dsimp only [X]; positivity))
  obtain ⟨n, hnscale, hnnear⟩ := (hscale.and hnear).exists
  have hncont : ContinuousAt (fun v => d.finiteMap hF n (p v)) u :=
    ((d.finiteMap_contDiff hF n).continuous.comp continuous_subtype_val).continuousAt.comp hp
  have hlocal : ∀ᶠ v in 𝓝 u, d.finiteMap hF n (p v) ∈ ball X (c X / 20) :=
    hncont.eventually (isOpen_ball.mem_nhds hnnear)
  refine ⟨n, ?_⟩
  filter_upwards [hlocal] with v hv
  exact d.limitMap_eq_finiteMap_of_mem_stopped_ball hF n hx hnscale.le (p v) hv

/-- The actual limit in any fixed affine Euclidean seed coordinates is smooth
at a parameter whose actual image is in the original unit ball and has positive
stopping scale. The same map agrees locally with a smooth finite-stage map. -/
theorem contDiffAt_limitMap_comp_affineIsometry_of_cutoff_pos
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S) (u : EuclideanSpace ℝ (Fin k)),
      d.limitMap hF (a u) ∈ ball (0 : E) 1 →
      0 < c (d.limitMap hF (a u)) → ContDiffAt ℝ ∞ (d.limitMap hF ∘ a) u := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a u hx hc
  obtain ⟨n, hlocal⟩ := d.exists_eventuallyEq_limitMap_comp_finiteMap hF hsmall
    (fun v => a v) a.continuous.continuousAt hx hc
  let i : EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] E := S.subtypeₐᵢ.comp a.toAffineIsometry
  have hfinite : ContDiffAt ℝ ∞ (fun v => d.finiteMap hF n (a v)) u :=
    ((d.finiteMap_contDiff hF n).comp i.toContinuousAffineMap.contDiff).contDiffAt
  exact hfinite.congr_of_eventuallyEq hlocal

/-- At a positive stopping scale inside the original unit ball, the actual
limit in fixed affine Euclidean seed coordinates has injective differential.
The same coordinate map is retained; no quantitative graph bound is asserted. -/
theorem fderiv_limitMap_comp_affineIsometry_injective_of_cutoff_pos
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S) (u : EuclideanSpace ℝ (Fin k)),
      d.limitMap hF (a u) ∈ ball (0 : E) 1 →
      0 < c (d.limitMap hF (a u)) →
      Function.Injective (fderiv ℝ (d.limitMap hF ∘ a) u) := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a u hx hc
  obtain ⟨n, hlocal⟩ := d.exists_eventuallyEq_limitMap_comp_finiteMap hF hsmall
    (fun v => a v) a.continuous.continuousAt hx hc
  let i : EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] E := S.subtypeₐᵢ.comp a.toAffineIsometry
  let f : EuclideanSpace ℝ (Fin k) → E := fun v => d.finiteMap hF n (a v)
  have hfinite : ContDiff ℝ ∞ f :=
    (d.finiteMap_contDiff hF n).comp i.toContinuousAffineMap.contDiff
  have hanti : AntilipschitzWith (2 ^ n) f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro v w
    have h := (d.finiteMap_antilipschitz_seed hF hsmall n).le_mul_dist (a v) (a w)
    rw [a.dist_map] at h
    exact h
  have hderiv : HasFDerivAt f (fderiv ℝ f u) u :=
    (hfinite.differentiable (by simp) u).hasFDerivAt
  have heq : fderiv ℝ (d.limitMap hF ∘ a) u = fderiv ℝ f u := hlocal.fderiv_eq
  rw [heq]
  exact (hderiv.antilipschitz hanti).injective

end Reifenberg.CutoffData
