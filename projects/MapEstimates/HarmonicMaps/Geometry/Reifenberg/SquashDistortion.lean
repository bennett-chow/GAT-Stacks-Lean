/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteGraphs
import HarmonicMaps.Geometry.Reifenberg.SquashDifferential
import HarmonicMaps.Analysis.InnerProductSpace.GraphDistortion
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local quadratic distance distortion for the actual finite construction

The local finite graph supplies height and slope with the same local coherence
error. Its actual stopped transition has quadratic horizontal derivative error
and linear normal derivative. Integration on a convex parameter disk followed
by the orthogonal secant estimate gives an additive squared-error distance bound.
Positive multiplicative or exponential bounds require separate smallness.
-/
open Set Metric EuclideanGeometry ContinuousLinearMap
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg

/-- A cutoff-budget-dependent coefficient for local squared-coherence
distance distortion of the actual stopped transitions. -/
def squashDistortionBound (M₁ M₂ : ℝ≥0) : ℝ≥0 :=
  let C := localGraphBound M₁ M₂
  let D := 1000 * M₁
  let H := 1024 + 32 * C + 2 * D * (2048 + 32 * C)
  let N := 2 * C + 32 + 4 * D * (32 + C)
  2 * H + H ^ 2 + C ^ 2 + N ^ 2

private theorem graph_image_distortion_of_derivative_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (q : E) (u : P → Pᗮ) (g : P → E) {U : Set P} (hU : Convex ℝ U)
    (hu : ∀ p ∈ U, DifferentiableAt ℝ u p)
    (hg : ∀ p ∈ U, DifferentiableAt ℝ g p)
    {c ε η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (huD : ∀ p ∈ U, ‖fderiv ℝ u p‖ ≤ ε)
    (hh : ∀ p ∈ U, ∀ v : P,
      ‖P.starProjection (fderiv ℝ g p v) - (v : E)‖ ≤ c * ‖v‖)
    (hn : ∀ p ∈ U, ∀ v : P,
      ‖Pᗮ.starProjection (fderiv ℝ g p v)‖ ≤ η * ‖v‖)
    {a b : P} (ha : a ∈ U) (hb : b ∈ U) :
    |dist (g a) (g b) - dist (q + (a : E) + (u a : E)) (q + (b : E) + (u b : E))| ≤
      (2 * c + c ^ 2 + ε ^ 2 + η ^ 2) *
        dist (q + (a : E) + (u a : E)) (q + (b : E) + (u b : E)) := by
  let H : P → E := fun p => P.starProjection (g p)
  let N : P → E := fun p => Pᗮ.starProjection (g p)
  have hHD (p : P) (hp : p ∈ U) : HasFDerivAt H
      (P.starProjection.comp (fderiv ℝ g p)) p :=
    P.starProjection.hasFDerivAt.comp p (hg p hp).hasFDerivAt
  have hND (p : P) (hp : p ∈ U) : HasFDerivAt N
      (Pᗮ.starProjection.comp (fderiv ℝ g p)) p :=
    Pᗮ.starProjection.hasFDerivAt.comp p (hg p hp).hasFDerivAt
  have hHbound (p : P) (hp : p ∈ U) : ‖fderiv ℝ H p - P.subtypeL‖ ≤ c := by
    rw [(hHD p hp).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro v
    exact hh p hp v
  have hNbound (p : P) (hp : p ∈ U) : ‖fderiv ℝ N p‖ ≤ η := by
    rw [(hND p hp).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hη
    intro v
    exact hn p hp v
  have hHsec := hU.norm_image_sub_le_of_norm_fderiv_le'
    (fun p hp => (hHD p hp).differentiableAt) hHbound hb ha
  have hNsec := hU.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hND p hp).differentiableAt) hNbound hb ha
  have husec := hU.norm_image_sub_le_of_norm_fderiv_le hu huD hb ha
  let R : P → E := fun p => q + (p : E) + (u p : E)
  have hRH (p : P) : P.starProjection (R p) = P.starProjection q + (p : E) := by
    simp only [R, map_add, P.starProjection_mem_subspace_eq_self,
      P.starProjection_apply_eq_zero_iff.mpr (u p).property, add_zero]
  have hRN (p : P) : Pᗮ.starProjection (R p) = Pᗮ.starProjection q + (u p : E) := by
    simp only [R, map_add, P.starProjection_orthogonal_val,
      P.starProjection_mem_subspace_eq_self,
      P.starProjection_apply_eq_zero_iff.mpr (u p).property, add_zero]
    abel
  have hRHdiff : P.starProjection (R a - R b) = (a : E) - (b : E) := by
    rw [map_sub, hRH, hRH, add_sub_add_left_eq_sub]
  have hRNdiff : Pᗮ.starProjection (R a - R b) = (u a : E) - (u b : E) := by
    rw [map_sub, hRN, hRN, add_sub_add_left_eq_sub]
  have h := P.abs_norm_sub_norm_le_of_projection_bounds
    (u := R a - R b) (v := g a - g b) hc
    (by
      rw [map_sub, hRHdiff]
      change ‖P.starProjection (g a - g b) - ((a - b : P) : E)‖ ≤ c * ‖a - b‖
      simpa only [H, map_sub, Submodule.subtypeL_apply, Submodule.coe_sub] using hHsec)
    (by
      rw [hRHdiff, hRNdiff]
      exact husec)
    (by
      rw [hRHdiff, map_sub]
      exact hNsec)
  simpa only [dist_eq_norm, R] using h

namespace CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- On a small ball in an actual finite image, the actual stopped transition
changes distances by at most a constant times the square of the local coherence
error. The existing global graph budget suffices for this additive estimate. -/
theorem abs_dist_squash_sub_dist_le_coherence_sq
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {b : E}
    (hb : b ∈ ball (0 : E) 1) (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ n)
    {z w : E}
    (hz : z ∈ d.finiteImage hF n ∩ ball b ((2 * (1 / 1000 : ℝ) ^ n) / 50))
    (hw : w ∈ d.finiteImage hF n ∩ ball b ((2 * (1 / 1000 : ℝ) ^ n) / 50)) :
    |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
      (squashDistortionBound M₁ M₂ : ℝ) *
        (coherenceError (ball 0 1) c L b (2 * (2 * (1 / 1000 : ℝ) ^ n))
          ((10 : ℝ) ^ 7)).toReal ^ 2 * dist z w := by
  classical
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let C := localGraphBound M₁ M₂
  let D : ℝ≥0 := 1000 * M₁
  let H : ℝ≥0 := 1024 + 32 * C + 2 * D * (2048 + 32 * C)
  let N : ℝ≥0 := 2 * C + 32 + 4 * D * (32 + C)
  let e : ℝ≥0 := (coherenceError (ball 0 1) c L b (2 * t) ((10 : ℝ) ^ 7)).toNNReal
  have ht : 0 < t := by dsimp [t]; positivity
  let B : ℝ≥0 := 256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂))
  have hA : (graphBound M₁ M₂ : ℝ) = 256000 + 256 + 4 * (B : ℝ) := by
    norm_num only [graphBound, B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hC : (C : ℝ) = 128 + (B : ℝ) / 1000 := by
    simp only [C, localGraphBound, B, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  have hsmallR : (graphBound M₁ M₂ : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    rw [hA] at hsmallR
    nlinarith [mul_nonneg B.coe_nonneg δ.coe_nonneg]
  have he : (e : ℝ) ≤ 4 * (δ : ℝ) := by
    have h := hF.coherenceError_le (by linarith) hb (by positivity : 0 < 2 * t)
      (by change c b ≤ t at hcb; linarith)
      (by norm_num : (10 : ℝ) ≤ 10 ^ 7) (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at hh
  have hCA : 4 * (C : ℝ) ≤ graphBound M₁ M₂ := by rw [hC, hA]; nlinarith [B.coe_nonneg]
  have hCe : (C : ℝ) * e ≤ 1 / 100000 := by
    have h₁ := mul_le_mul_of_nonneg_left he C.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right hCA δ.coe_nonneg
    nlinarith
  have hClo : 128 ≤ (C : ℝ) := by
    rw [hC]
    exact le_add_of_nonneg_right (by positivity)
  have he1 : (e : ℝ) ≤ 1 := by nlinarith [e.coe_nonneg]
  have hγ1 : 32 * (e : ℝ) ≤ 1 := by nlinarith [e.coe_nonneg]
  have hε1 : (C : ℝ) * e ≤ 1 := by linarith
  have hH : (H : ℝ) = 1024 + 32 * (C : ℝ) + 2 * D * (2048 + 32 * C) := by
    simp only [H, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hN : (N : ℝ) = 2 * (C : ℝ) + 32 + 4 * D * (32 + C) := by
    simp only [N, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hHcoeff : (32 * (e : ℝ)) ^ 2 + 32 * e * (C * e) +
      D * (1 + C * e) * (2 * (32 * e) ^ 2 + 32 * e * (C * e)) ≤ H * e ^ 2 := by
    calc
      _ = (1024 + 32 * (C : ℝ) + D * (1 + C * e) * (2048 + 32 * C)) * e ^ 2 := by ring
      _ ≤ (1024 + 32 * (C : ℝ) + D * 2 * (2048 + 32 * C)) * e ^ 2 := by
        gcongr
        linarith
      _ = _ := by rw [hH]; ring
  have hNcoeff : (C : ℝ) * e + 32 * e + (32 * e) ^ 2 * (C * e) +
      D * (1 + C * e) * (2 * (32 * e) + (1 + (32 * e) ^ 2) * (C * e)) ≤ N * e := by
    have hγsq : (32 * (e : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hγ1
    calc
      _ ≤ (C : ℝ) * e + 32 * e + 1 * (C * e) +
          D * 2 * (2 * (32 * e) + (1 + 1) * (C * e)) := by
        gcongr
        linarith
      _ = _ := by rw [hN]; ring
  let P := extendedPlane c L (partitionScale d.cutoff n) b t
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) ht
    (d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n b hb hcb).eq_of_nhds).le
  obtain ⟨u, hu, _hinc, hclip, hbounds⟩ :=
    d.finiteImage_exists_normal_graph_with_coherence_bounds hF hsmall n hb hcb
  let q : P := orthogonalProjection P b
  let R : P.direction → E := fun p => (q : E) + (p : E) + (u p : E)
  have hzclip : z ∈ ball b (t / 3) := by
    have hzb : dist z b < t / 50 := hz.2
    change dist z b < t / 3
    linarith
  have hwclip : w ∈ ball b (t / 3) := by
    have hwb : dist w b < t / 50 := hw.2
    change dist w b < t / 3
    linarith
  have hzin : z ∈ R '' ball (0 : P.direction) (t / 2) := by
    have h : z ∈ d.finiteImage hF n ∩ ball b (t / 3) := ⟨hz.1, hzclip⟩
    rw [hclip] at h
    exact h.1
  have hwin : w ∈ R '' ball (0 : P.direction) (t / 2) := by
    have h : w ∈ d.finiteImage hF n ∩ ball b (t / 3) := ⟨hw.1, hwclip⟩
    rw [hclip] at h
    exact h.1
  obtain ⟨a, ha, haz⟩ := hzin
  obtain ⟨v, hv, hvw⟩ := hwin
  have han : ‖a‖ ≤ dist z b := by
    have h := P.norm_tangent_le_dist_graph_point b a (u a)
    change ‖a‖ ≤ dist (R a) b at h
    rwa [haz] at h
  have hvn : ‖v‖ ≤ dist w b := by
    have h := P.norm_tangent_le_dist_graph_point b v (u v)
    change ‖v‖ ≤ dist (R v) b at h
    rwa [hvw] at h
  have hu0 (p : P.direction) (hp : p ∈ ball (0 : P.direction) (t / 2)) :
      ‖u p‖ ≤ (C : ℝ) * e * t := (hbounds p hp).1
  have hu1 (p : P.direction) (hp : p ∈ ball (0 : P.direction) (t / 2)) :
      ‖fderiv ℝ u p‖ ≤ (C : ℝ) * e := (hbounds p hp).2.1
  have hoffset : dist b (q : E) < t / 50 + (C : ℝ) * e * t := by
    have h := P.dist_projection_le_dist_graph_point_add b q a (u a)
    change dist b (q : E) ≤ dist b (R a) + ‖u a‖ at h
    rw [haz, dist_comm b z] at h
    have hzb : dist z b < t / 50 := hz.2
    linarith [hu0 a ha]
  have hsmallt := mul_le_mul_of_nonneg_right hCe ht.le
  have hqball : (q : E) ∈ ball b t := by
    change dist (q : E) b < t
    rw [dist_comm]
    linarith
  let U := ball (0 : P.direction) (t / 4)
  have hU : U ⊆ ball (0 : P.direction) (t / 2) := ball_subset_ball (by linarith)
  have haU : a ∈ U := by
    change dist a 0 < t / 4
    rw [dist_zero_right]
    have hzb : dist z b < t / 50 := hz.2
    linarith
  have hvU : v ∈ U := by
    change dist v 0 < t / 4
    rw [dist_zero_right]
    have hwb : dist w b < t / 50 := hw.2
    linarith
  have hR (p : P.direction) (hp : p ∈ U) : R p ∈ ball b t := by
    have hpn : ‖p‖ < t / 4 := by simpa only [U, mem_ball, dist_zero_right] using hp
    have hnorm : ‖R p - (q : E)‖ ≤ ‖p‖ + ‖u p‖ := by
      have heq : R p - (q : E) = (p : E) + (u p : E) := by dsimp [R]; abel
      rw [heq]
      exact norm_add_le _ _
    have h := dist_triangle (R p) (q : E) b
    rw [dist_eq_norm (R p) (q : E), dist_comm (q : E) b] at h
    change dist (R p) b < t
    linarith [hu0 p (hU hp)]
  have hcoord (p : P.direction) : P.direction.starProjection (R p - q) = p := by
    have heq : R p - (q : E) = (p : E) + (u p : E) := by dsimp [R]; abel
    rw [heq, map_add, P.direction.starProjection_mem_subspace_eq_self,
      P.direction.starProjection_apply_eq_zero_iff.mpr (u p).property, add_zero]
  have hnormal (p : P.direction) :
      (R p - q) - P.direction.starProjection (R p - q) = u p := by
    rw [hcoord]
    dsimp [R]
    abel
  have huD (p : P.direction) (hp : p ∈ U) : DifferentiableAt ℝ u p :=
    ((hu.mono hU).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by norm_num)
  let G : P.direction → E := fun p => d.squash hF n (R p)
  have hGD (p : P.direction) (hp : p ∈ U) : HasFDerivAt G
      ((fderiv ℝ (d.squash hF n) (R p)).comp
        (P.direction.subtypeL + P.directionᗮ.subtypeL.comp (fderiv ℝ u p))) p := by
    have hRD : HasFDerivAt R
        (P.direction.subtypeL + P.directionᗮ.subtypeL.comp (fderiv ℝ u p)) p :=
      (P.direction.subtypeL.hasFDerivAt.const_add (q : E)).add
        (P.directionᗮ.subtypeL.hasFDerivAt.comp p (huD p hp).hasFDerivAt)
    have hsD : DifferentiableAt ℝ (d.squash hF n) (R p) :=
      ((d.squash_contDiff hF n).differentiable (by norm_num)).differentiableAt
    exact hsD.hasFDerivAt.comp p hRD
  have hpoint (p : P.direction) (hp : p ∈ U) (v : P.direction) :
      ‖P.direction.starProjection (fderiv ℝ G p v) - (v : E)‖ ≤ (H : ℝ) * e ^ 2 * ‖v‖ ∧
        ‖P.directionᗮ.starProjection (fderiv ℝ G p v)‖ ≤ (N : ℝ) * e * ‖v‖ := by
    have hpn : ‖p‖ < t / 4 := by simpa only [U, mem_ball, dist_zero_right] using hp
    have hν : ‖(fderiv ℝ u p v : E)‖ ≤ (C : ℝ) * e * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hu1 p (hU hp)) (norm_nonneg _))
    have h := d.squash_fderiv_projection_bounds hF hδ n hb hcb q (R p) ((C : ℝ) * e)
      (by positivity) hqball (hR p hp)
      (by rw [hcoord]; change ‖p‖ ≤ t; linarith)
      (by rw [hnormal]; exact hu0 p (hU hp))
      (v : E) (fderiv ℝ u p v : E) v.property (fderiv ℝ u p v).property hν
    rw [(hGD p hp).fderiv]
    constructor
    · exact h.1.trans (mul_le_mul_of_nonneg_right hHcoeff (norm_nonneg _))
    · exact h.2.trans (mul_le_mul_of_nonneg_right hNcoeff (norm_nonneg _))
  have hsec := graph_image_distortion_of_derivative_bounds P.direction (q : E) u G
    (convex_ball (0 : P.direction) (t / 4)) huD
    (fun p hp => (hGD p hp).differentiableAt)
    (by positivity : 0 ≤ (H : ℝ) * e ^ 2)
    (by positivity : 0 ≤ (N : ℝ) * e)
    (fun p hp => hu1 p (hU hp)) (fun p hp v => (hpoint p hp v).1)
    (fun p hp v => (hpoint p hp v).2) haU hvU
  have hfour : ((H : ℝ) * e ^ 2) ^ 2 ≤ H ^ 2 * e ^ 2 := by
    have he2 : (e : ℝ) ^ 2 ≤ 1 := pow_le_one₀ e.coe_nonneg he1
    calc
      _ = (H : ℝ) ^ 2 * ((e : ℝ) ^ 2 * e ^ 2) := by ring
      _ ≤ (H : ℝ) ^ 2 * (1 * e ^ 2) := by gcongr
      _ = _ := by ring
  have hcoeff : 2 * ((H : ℝ) * e ^ 2) + (H * e ^ 2) ^ 2 + (C * e) ^ 2 + (N * e) ^ 2 ≤
      (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2 := by
    calc
      _ ≤ 2 * ((H : ℝ) * e ^ 2) + H ^ 2 * e ^ 2 + (C * e) ^ 2 + (N * e) ^ 2 := by gcongr
      _ = _ := by
        change _ = ((2 * H + H ^ 2 + C ^ 2 + N ^ 2 : ℝ≥0) : ℝ) * e ^ 2
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
        ring
  have hdist : |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
      (2 * ((H : ℝ) * e ^ 2) + (H * e ^ 2) ^ 2 + (C * e) ^ 2 + (N * e) ^ 2) * dist z w := by
    change |dist (G a) (G v) - dist (R a) (R v)| ≤ _ * dist (R a) (R v) at hsec
    simpa only [G, haz, hvw] using hsec
  exact hdist.trans (mul_le_mul_of_nonneg_right hcoeff dist_nonneg)

end CutoffData
end Reifenberg
