/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteImmersion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

import HarmonicMaps.Geometry.AffineDistance

/-!
# The actual limit on the seed plane

The actual finite maps converge uniformly on the entire seed. Their geometric
tail decays faster than their coarse inverse constants grow, so the limit is
injective. Exterior identity and continuity then give a closed topological
embedding. This gives no uniform inverse Lipschitz bound or limiting immersion.
-/
open Set Metric Filter
open scoped NNReal ContDiff Topology
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The canonical limit of the actual finite maps, with domain the actual seed.
Convergence is established below under the same smallness condition as the
finite graph theorem. -/
def limitMap (x : L 0 ((c 0 + 2) / 2)) : E :=
  limUnder atTop (fun n => d.finiteMap hF n x)

private theorem finiteMap_step_dist_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (x : L 0 ((c 0 + 2) / 2)) (n : ℕ) :
    dist (d.finiteMap hF n x) (d.finiteMap hF (n + 1) x) ≤
      2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) * (1 / 1000 : ℝ) ^ n := by
  have h := d.finiteImage_dist_squash_le hF hsmall n (d.finiteMap hF n x)
    (mem_image_of_mem (d.finiteMap hF n) x.property)
  simpa only [finiteMap, Function.comp_apply, dist_comm, mul_left_comm, mul_assoc] using h

/-- Every actual finite-map trajectory on the seed converges to its canonical
limit. No convergence is asserted for ambient inputs outside the seed. -/
theorem finiteMap_tendsto_limitMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (x : L 0 ((c 0 + 2) / 2)) :
    Tendsto (fun n => d.finiteMap hF n x) atTop (𝓝 (d.limitMap hF x)) := by
  exact (cauchySeq_of_le_geometric (1 / 1000 : ℝ)
    (2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)) (by norm_num)
    (d.finiteMap_step_dist_le hF hsmall x)).tendsto_limUnder

/-- The exact geometric tail is uniform over the whole seed plane. -/
theorem dist_finiteMap_limitMap_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (x : L 0 ((c 0 + 2) / 2)) :
    dist (d.finiteMap hF n x) (d.limitMap hF x) ≤
      2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) * (1 / 1000 : ℝ) ^ n /
        (1 - (1 / 1000 : ℝ)) := by
  exact dist_le_of_le_geometric_of_tendsto (1 / 1000 : ℝ)
    (2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)) (by norm_num)
    (d.finiteMap_step_dist_le hF hsmall x) (d.finiteMap_tendsto_limitMap hF hsmall x) n

/-- The finite maps converge uniformly on the entire seed, not merely on compact
subsets or on a bounded portion of the seed. -/
theorem tendstoUniformly_finiteMap_limitMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    TendstoUniformly (fun n (x : L 0 ((c 0 + 2) / 2)) => d.finiteMap hF n x)
      (d.limitMap hF) atTop := by
  have ht : Tendsto
      (fun n : ℕ => 2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
        (1 / 1000 : ℝ) ^ n / (1 - (1 / 1000 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1)).const_mul
          (2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ))).div_const (1 - (1 / 1000 : ℝ))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 ht).2 ε hε] with n hn x
  rw [dist_comm]
  exact (d.dist_finiteMap_limitMap_le hF hsmall n x).trans_lt hn

/-- Continuity follows from uniform convergence of the actual smooth finite maps. -/
theorem limitMap_continuous
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) : Continuous (d.limitMap hF) := by
  apply (d.tendstoUniformly_finiteMap_limitMap hF hsmall).continuous
  exact (Eventually.of_forall (fun n =>
    (d.finiteMap_contDiff hF n).continuous.comp continuous_subtype_val)).frequently

/-- The geometric tail defeats the growing coarse inverse constant, preventing
any two distinct seed points from merging in the actual limit. -/
theorem limitMap_injective
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) : Function.Injective (d.limitMap hF) := by
  intro x y hxy
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have hb (n : ℕ) : dist x y ≤ (4 * e / (1 - (1 / 1000 : ℝ))) *
      (2 * (1 / 1000 : ℝ)) ^ n := by
    have hx := d.dist_finiteMap_limitMap_le hF hsmall n x
    have hy := d.dist_finiteMap_limitMap_le hF hsmall n y
    have hp : dist (d.finiteMap hF n x) (d.finiteMap hF n y) ≤
        4 * e * (1 / 1000 : ℝ) ^ n / (1 - (1 / 1000 : ℝ)) := by
      have htriangle := dist_triangle (d.finiteMap hF n x) (d.limitMap hF x)
        (d.finiteMap hF n y)
      rw [hxy, dist_comm (d.limitMap hF y) (d.finiteMap hF n y)] at htriangle
      change dist (d.finiteMap hF n x) (d.limitMap hF x) ≤
        2 * e * (1 / 1000 : ℝ) ^ n / (1 - (1 / 1000 : ℝ)) at hx
      change dist (d.finiteMap hF n y) (d.limitMap hF y) ≤
        2 * e * (1 / 1000 : ℝ) ^ n / (1 - (1 / 1000 : ℝ)) at hy
      rw [hxy] at hx
      calc
        _ ≤ 2 * e * (1 / 1000 : ℝ) ^ n / (1 - (1 / 1000 : ℝ)) +
            2 * e * (1 / 1000 : ℝ) ^ n / (1 - (1 / 1000 : ℝ)) :=
          htriangle.trans (add_le_add hx hy)
        _ = _ := by ring
    calc
      dist x y ≤ (2 : ℝ) ^ n * dist (d.finiteMap hF n x) (d.finiteMap hF n y) := by
        simpa only [NNReal.coe_pow, NNReal.coe_ofNat] using
          (d.finiteMap_antilipschitz_seed hF hsmall n).le_mul_dist x y
      _ ≤ (2 : ℝ) ^ n * (4 * e * (1 / 1000 : ℝ) ^ n /
          (1 - (1 / 1000 : ℝ))) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (4 * e / (1 - (1 / 1000 : ℝ))) * (2 * (1 / 1000 : ℝ)) ^ n := by
        rw [mul_pow]
        ring
  have ht : Tendsto (fun n : ℕ => (4 * e / (1 - (1 / 1000 : ℝ))) *
      (2 * (1 / 1000 : ℝ)) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2 * (1 / 1000 : ℝ))
        (by norm_num : 2 * (1 / 1000 : ℝ) < 1)).const_mul
          (4 * e / (1 - (1 / 1000 : ℝ)))
  exact dist_le_zero.mp (ge_of_tendsto ht (Eventually.of_forall hb))

/-- Every actual finite composition fixes ambient points outside the radius-two
ball. This uses only support control, without the graph smallness hypothesis. -/
theorem finiteMap_eq_self_of_two_le_norm (n : ℕ) {x : E} (hx : 2 ≤ ‖x‖) :
    d.finiteMap hF n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change d.squash hF n (d.finiteMap hF n x) = x
    rw [ih]
    apply d.squash_eq_self_of_cutoff_eq_zero hF n
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := d.cutoff_tsupport_subset_ball n hmem
    exact (not_lt_of_ge hx) (by simpa only [mem_ball, dist_zero_right] using hball)

/-- The actual limit fixes every seed point outside the radius-two ball.
The trajectory is constant there, so no smallness hypothesis is needed. -/
theorem limitMap_eq_self_of_two_le_norm
    (x : L 0 ((c 0 + 2) / 2)) (hx : 2 ≤ ‖(x : E)‖) : d.limitMap hF x = (x : E) := by
  have heq : (fun n => d.finiteMap hF n x) = (fun _ : ℕ => (x : E)) := by
    funext n
    exact d.finiteMap_eq_self_of_two_le_norm hF n hx
  have ht : Tendsto (fun n => d.finiteMap hF n x) atTop (𝓝 (x : E)) := by
    rw [heq]
    exact tendsto_const_nhds
  exact ht.limUnder_eq

/-- The limit is proper because it agrees with the proper seed inclusion
outside a compact set. -/
theorem limitMap_isProperMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) : IsProperMap (d.limitMap hF) := by
  have hseed : IsClosed (L 0 ((c 0 + 2) / 2) : Set E) :=
    (AffineSubspace.isClosed_direction_iff _).mp
      (L 0 ((c 0 + 2) / 2)).direction.closed_of_finiteDimensional
  have hproper : IsProperMap (fun x : L 0 ((c 0 + 2) / 2) => (x : E)) :=
    isProperMap_id.restrict hseed
  have hinc := (isProperMap_iff_tendsto_cocompact.mp hproper).2
  have heq : (fun x : L 0 ((c 0 + 2) / 2) => (x : E)) =ᶠ[cocompact _] d.limitMap hF := by
    filter_upwards [hinc.eventually ((isCompact_closedBall (0 : E) 2).compl_mem_cocompact)]
      with x hx
    apply (d.limitMap_eq_self_of_two_le_norm hF x ?_).symm
    have hnot : ¬ ‖(x : E)‖ ≤ 2 := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right] using hx
    exact (lt_of_not_ge hnot).le
  exact isProperMap_iff_tendsto_cocompact.mpr
    ⟨d.limitMap_continuous hF hsmall, hinc.congr' heq⟩

/-- The canonical limit is a closed topological embedding of the entire seed. -/
theorem limitMap_isClosedEmbedding
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    Topology.IsClosedEmbedding (d.limitMap hF) := by
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (d.limitMap_continuous hF hsmall) (d.limitMap_injective hF hsmall)
    (d.limitMap_isProperMap hF hsmall).isClosedMap

end Reifenberg.CutoffData
end

/-!
# Actual coarse-seed witnesses for fourfold limit geometry

The constant coarse family identifies the actual seed.
The stage-zero uniform tail is evaluated at that same seed point, including
the projected seed used in the far branch of annular localization. No harmonic
map, desired localization, or substitute carrier is assumed.
-/

open Set Metric
open scoped NNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (D : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A point of the coarse direction plane gives an explicit point of the SAME
actual fourfold image, using one quarter of that point as the seed. -/
theorem exists_fourfold_limit_point_near_coarse_seed
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (P : Submodule ℝ E)
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P.toAffineSubspace)
    (a w : E) (hw : w ∈ P) :
    ∃ p : L 0 ((c 0 + 2) / 2),
      (p : E) = (1 / 4 : ℝ) • w ∧
      dist (a + (4 : ℝ) • D.limitMap hF p) (a + w) ≤
        8 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) := by
  have hseed : L 0 ((c 0 + 2) / 2) = P.toAffineSubspace :=
    hcoarse _ hF.seed_scale_properties.1 hF.seed_scale_properties.2.2.1
  let p : L 0 ((c 0 + 2) / 2) := ⟨(1 / 4 : ℝ) • w, by
    rw [hseed]
    exact P.smul_mem _ hw⟩
  have hp : (p : E) = (1 / 4 : ℝ) • w := rfl
  have hfour : (4 : ℝ) • (p : E) = w := by
    rw [hp, smul_smul]
    norm_num
  have htail : dist (p : E) (D.limitMap hF p) ≤
      2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) := by
    simpa only [finiteMap, id_eq, pow_zero, mul_one] using
      D.dist_finiteMap_limitMap_le hF hsmall 0 p
  refine ⟨p, hp, ?_⟩
  calc
    dist (a + (4 : ℝ) • D.limitMap hF p) (a + w) =
        4 * dist (p : E) (D.limitMap hF p) := by
      rw [← hfour, dist_add_left, dist_smul₀, Real.norm_ofNat, dist_comm]
    _ ≤ 4 * (2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) /
        (1 - (1 / 1000 : ℝ))) := mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = _ := by ring

/-- Project onto the actual coarse seed, then evaluate the actual limit at that
same seed point. This bounds carrier distance by normal separation plus the
explicit global displacement; it is valid for every ambient point. -/
theorem infDist_fourfold_limitMap_le_normal_add_of_constant_coarse
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (P : Submodule ℝ E)
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P.toAffineSubspace)
    (a x : E) :
    infDist x (range (fun p => a + (4 : ℝ) • D.limitMap hF p)) ≤
      ‖Pᗮ.starProjection (x - a)‖ +
        8 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) := by
  obtain ⟨p, _hp, htail⟩ := D.exists_fourfold_limit_point_near_coarse_seed
    hF hsmall P hcoarse a (P.starProjection (x - a)) (P.starProjection_apply_mem _)
  have hnormal : dist x (a + P.starProjection (x - a)) =
      ‖Pᗮ.starProjection (x - a)‖ := by
    rw [dist_eq_norm, Submodule.starProjection_orthogonal_val]
    congr 1
    abel
  calc
    infDist x (range (fun p => a + (4 : ℝ) • D.limitMap hF p)) ≤
        dist x (a + (4 : ℝ) • D.limitMap hF p) :=
      infDist_le_dist_of_mem ⟨p, rfl⟩
    _ ≤ dist x (a + P.starProjection (x - a)) +
        dist (a + P.starProjection (x - a)) (a + (4 : ℝ) • D.limitMap hF p) :=
      dist_triangle _ _ _
    _ ≤ ‖Pᗮ.starProjection (x - a)‖ +
        8 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) := by
      rw [hnormal]
      exact add_le_add le_rfl (by simpa only [dist_comm] using htail)

private theorem fourfold_seed_error_lt_one_div_eight_hundred
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    8 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) <
      1 / 800 := by
  have he : ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
    exact_mod_cast hsmall
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 1000)).mpr
  linarith only [he]

/-- The usual graph budget already makes the global seed displacement smaller
than 1/800. A point farther than 1/400 from the actual fourfold image is therefore
separated normally from the coarse affine plane by more than 1/800. -/
theorem one_div_eight_hundred_lt_normal_of_far_fourfold_limitMap
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (P : Submodule ℝ E)
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P.toAffineSubspace)
    (a x : E)
    (hfar : (1 / 400 : ℝ) <
      infDist x (range (fun p => a + (4 : ℝ) • D.limitMap hF p))) :
    (1 / 800 : ℝ) < ‖Pᗮ.starProjection (x - a)‖ := by
  have hbound := D.infDist_fourfold_limitMap_le_normal_add_of_constant_coarse
    hF hsmall P hcoarse a x
  have he := fourfold_seed_error_lt_one_div_eight_hundred hsmall
  linarith only [hfar, hbound, he]

/-- The zero seed supplies an actual point in the original two-ball, and one
fixed witness bounds the distance of every point of the original one-ball to
the truncated actual carrier. No nearest-point or closure argument is needed. -/
theorem exists_zero_seed_fourfold_limit_point_in_original_two_ball
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (P : Submodule ℝ E)
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P.toAffineSubspace)
    (o a : E) (ha : a ∈ ball o 1) :
    ∃ p : L 0 ((c 0 + 2) / 2), (p : E) = 0 ∧
      (a + (4 : ℝ) • D.limitMap hF p) ∈
        range (fun q => a + (4 : ℝ) • D.limitMap hF q) ∩ ball o 2 ∧
      dist (a + (4 : ℝ) • D.limitMap hF p) a ≤
        8 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) ∧
      ∀ x ∈ ball o 1,
        dist x (a + (4 : ℝ) • D.limitMap hF p) < 3 ∧
        infDist x ((range (fun q => a + (4 : ℝ) • D.limitMap hF q)) ∩ ball o 2) < 3 := by
  obtain ⟨p, hp, htail⟩ := D.exists_fourfold_limit_point_near_coarse_seed
    hF hsmall P hcoarse a 0 P.zero_mem
  have hpzero : (p : E) = 0 := by simpa only [smul_zero] using hp
  have hdist : dist (a + (4 : ℝ) • D.limitMap hF p) a ≤
      8 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) := by
    simpa only [add_zero] using htail
  have he := fourfold_seed_error_lt_one_div_eight_hundred hsmall
  have hda : dist a o < 1 := ha
  have hball : a + (4 : ℝ) • D.limitMap hF p ∈ ball o 2 := by
    have ht := dist_triangle (a + (4 : ℝ) • D.limitMap hF p) a o
    change dist (a + (4 : ℝ) • D.limitMap hF p) o < 2
    linarith only [ht, hdist, he, hda]
  have hmem : a + (4 : ℝ) • D.limitMap hF p ∈
      range (fun q => a + (4 : ℝ) • D.limitMap hF q) ∩ ball o 2 :=
    ⟨⟨p, rfl⟩, hball⟩
  refine ⟨p, hpzero, hmem, hdist, ?_⟩
  intro x hx
  have hxo : dist x o < 1 := hx
  have hpoint : dist x (a + (4 : ℝ) • D.limitMap hF p) < 3 := by
    have ht := dist_triangle4 x o a (a + (4 : ℝ) • D.limitMap hF p)
    rw [dist_comm o a, dist_comm a (a + (4 : ℝ) • D.limitMap hF p)] at ht
    linarith only [ht, hxo, hda, hdist, he]
  exact ⟨hpoint, (infDist_le_dist_of_mem hmem).trans_lt hpoint⟩

end Reifenberg.CutoffData
end
