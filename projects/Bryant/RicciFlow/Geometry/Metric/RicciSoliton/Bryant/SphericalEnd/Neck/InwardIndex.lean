/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import DifferentialGeometry.Topology.Ends.EscapingComponent

/-!
# The inward index estimate for a steady-soliton level

For the convention Ric = Hess f set `v = |∇f|`, `B² = R + v²`, and orient a
regular potential level by the unit normal `n = ∇f/v`. Its mean curvature
satisfies `v H = R − Ric(n,n)`. A nearly axial neck has `2 Ric(n,n) < R`,
so `H + v > B`.

The index inequality from a hypersurface to a point on its decreasing-potential
side, with test vectors `(1-t/L)Eᵢ` parallel to the initial level, has boundary
term `-H`. Along the inward unit normal geodesic let `w = (f ∘ γ)′`. Then
`w(0) = -v`, `w′ = Ric(γ′,γ′)`, and `w ≥ -B`. Integration by parts bounds
the weighted curvature term. The resulting uniform upper bound on the distance
to a compact level implies compact closure of its inward side in a proper space.
-/

open Set MeasureTheory Metric Filter
open scoped Interval Topology
noncomputable section
namespace BryantBlueprint.SphericalEnd

/-- A regular neck level with axial Ricci less than half the scalar curvature
has strictly positive excess of its weighted mean curvature over the global
gradient bound. -/
theorem inward_mean_gap_pos {v B R radialRic H : ℝ} (hv : 0 < v)
    (hham : R + v ^ 2 = B ^ 2) (hmean : v * H = R - radialRic) (hax : 2 * radialRic < R) :
    0 < H + v - B := by
  by_contra! h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.le h, sq_nonneg (B - v)]

/-- Integration along one inward unit normal segment. Only the lower bound on
the directional derivative of the potential is used. -/
theorem weighted_line_curvature_lower {L B : ℝ} (hL : 0 < L) {w ρ : ℝ → ℝ}
    (hw : ∀ t ∈ Icc 0 L, HasDerivAt w (ρ t) t) (hc : ContinuousOn ρ (Icc 0 L))
    (hgrad : ∀ t ∈ Icc 0 L, -B ≤ w t) :
    -(w 0 + B) ≤ ∫ t in 0..L, (1 - t / L) ^ 2 * ρ t := by
  let u := fun t : ℝ => 1 - t / L
  have hu (t : ℝ) : HasDerivAt u (-(1 / L)) t := by
    convert! ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const L)) using 1
    simp
  let G := fun t : ℝ => u t ^ 2 * (w t + B)
  let D := fun t : ℝ => (2 * u t * (-(1 / L))) * (w t + B) + u t ^ 2 * ρ t
  have hD (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt G (D t) t := by
    convert! (((hu t).pow 2).mul ((hw t ht).add_const B)) using 1
    simp [D]
  have contU : Continuous u := continuous_const.sub (continuous_id.div_const L)
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hL.le
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (((contU.pow 2).continuousOn.mul hc).integrableOn_compact isCompact_Icc)
    (φ := fun t => u t ^ 2 * ρ t) (fun t ht => by
      dsimp only [D]
      have hnon : 0 ≤ u t := sub_nonneg.mpr ((div_le_one hL).mpr ht.2.le)
      have hneg : 2 * u t * (-(1 / L)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hnon) (by simp [hL.le])
      have hwB : 0 ≤ w t + B := by linarith [hgrad t (Ioo_subset_Icc_self ht)]
      linarith [mul_nonpos_of_nonpos_of_nonneg hneg hwB])
  simpa [G, u, hL.ne'] using h

/-- The same estimate with the unit geodesic directed from the distant point
towards the level. This orientation matches comparison for an exponential branch. -/
theorem weighted_line_curvature_lower_at_endpoint {L B : ℝ} (hL : 0 < L) {w ρ : ℝ → ℝ}
    (hw : ∀ t ∈ Icc 0 L, HasDerivAt w (ρ t) t) (hc : ContinuousOn ρ (Icc 0 L))
    (hgrad : ∀ t ∈ Icc 0 L, w t ≤ B) :
    w L - B ≤ ∫ t in 0..L, (t / L) ^ 2 * ρ t := by
  let σ := fun t : ℝ => L - t
  have hm : MapsTo σ (Icc 0 L) (Icc 0 L) := fun t ht =>
    ⟨sub_nonneg.mpr ht.2, sub_le_self L ht.1⟩
  have hσ (t : ℝ) : HasDerivAt σ (-1) t := by
    convert! (hasDerivAt_const t L).sub (hasDerivAt_id t) using 1
    simp
  have hrev (t : ℝ) (ht : t ∈ Icc 0 L) :
      HasDerivAt (fun s => -w (σ s)) (ρ (σ t)) t := by
    convert! (((hw _ (hm ht)).comp t (hσ t)).neg) using 1
    ring
  have h := weighted_line_curvature_lower hL hrev (hc.comp
    (continuous_const.sub continuous_id).continuousOn hm) (fun t ht => neg_le_neg (hgrad _ (hm ht)))
  have hweight (t : ℝ) : (1 - t / L) ^ 2 * ρ (σ t) = (σ t / L) ^ 2 * ρ (σ t) := by
    dsimp [σ]
    field_simp
  rw [intervalIntegral.integral_congr (fun t _ => hweight t)] at h
  have heq := intervalIntegral.integral_comp_sub_left (fun t => (t / L) ^ 2 * ρ t)
    (a := 0) (b := L) L
  change (∫ t in 0..L, (σ t / L) ^ 2 * ρ (σ t)) = _ at heq
  rw [heq] at h
  simpa [σ, add_comm] using h

/-- With the inward normal orientation, the trace of the second variation forces
a quantitative length bound. The coefficient `k` is the dimension of the level. -/
theorem inward_index_length_bound {L v H B k : ℝ} (hL : 0 < L) {w ρ : ℝ → ℝ}
    (hw : ∀ t ∈ Icc 0 L, HasDerivAt w (ρ t) t) (hc : ContinuousOn ρ (Icc 0 L))
    (hgrad : ∀ t ∈ Icc 0 L, -B ≤ w t) (hinit : w 0 = -v)
    (hindex : 0 ≤ -H + k / L - ∫ t in 0..L, (1 - t / L) ^ 2 * ρ t) :
    (H + v - B) * L ≤ k := by
  have h := weighted_line_curvature_lower hL hw hc hgrad
  rw [hinit] at h
  exact (le_div_iff₀ hL).mp (by linarith)

/-- A uniform inward index gap on minimizing normals gives compact closure of the
side, using the distance of each point to the compact middle as the segment length. -/
theorem isCompact_closure_of_inward_index {X : Type*} [MetricSpace X] [ProperSpace X]
    {K U : Set X} (hK : IsCompact K) (hKn : K.Nonempty) {δ B k : ℝ} (hδ : 0 < δ)
    (hseg : ∀ x ∈ U, 0 < infDist x K →
      ∃ (v H : ℝ) (w ρ : ℝ → ℝ), δ ≤ H + v - B ∧
        (∀ t ∈ Icc 0 (infDist x K), HasDerivAt w (ρ t) t) ∧
        ContinuousOn ρ (Icc 0 (infDist x K)) ∧
        (∀ t ∈ Icc 0 (infDist x K), -B ≤ w t) ∧ w 0 = -v ∧
        0 ≤ -H + k / infDist x K - ∫ t in 0..infDist x K, (1 - t / infDist x K) ^ 2 * ρ t) :
    IsCompact (closure U) := by
  by_contra h
  obtain ⟨x, hx, hL⟩ :=
    DifferentialGeometry.Geometry.Topology.exists_infDist_gt_of_not_isCompact_closure hK hKn h
      (max 0 (k / δ))
  have hp := (le_max_left 0 _).trans_lt hL
  obtain ⟨v, H, w, ρ, hgap, hw, hc, hg, h0, hi⟩ := hseg x hx hp
  have hb := inward_index_length_bound hp hw hc hg h0 hi
  have hgt := (div_lt_iff₀ hδ).mp ((le_max_right 0 _).trans_lt hL)
  nlinarith [mul_le_mul_of_nonneg_right hgap hp.le]

end BryantBlueprint.SphericalEnd
