/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Analysis.InnerProductSpace.OrthogonalPlaneCompactness
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Attainment of affine-plane fit for arbitrary Borel measures

On a bounded ball, fixed-rank projection compactness, bounded nearest anchors
and Fatou give an actual minimizing affine plane. Zero mass, zero infimum and
infinite infimum are included; no finite positive-mass subset is assumed.
Source: working2026-10-26-v78, Chapter6, `l:reifenberg:beta_plane_attainment`.
This does not identify minimizing planes with an assigned annular family.
-/

open Filter Set Metric MeasureTheory EuclideanGeometry
open scoped ENNReal Topology
noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem bounded_ball_offset_of_cost_le
    (μ : Measure E) (P : AffineSubspace ℝ E) (x : E)
    {r ν B : ℝ} (hr : 0 < r) (hν : 0 < ν) (hB : 0 ≤ B)
    (hmass : ENNReal.ofReal ν ≤ μ (ball x r))
    (hcost : (∫⁻ y in ball x r,
      ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ) ≤ ENNReal.ofReal B) :
    infDist x (P : Set E) ≤ 2 * r + B / ν + 1 := by
  have hdiv : 0 ≤ B / ν := div_nonneg hB hν.le
  by_cases hclose : infDist x (P : Set E) ≤ r
  · linarith
  have hq : 0 ≤ infDist x (P : Set E) - r := by linarith
  have hpoint (y : E) (hy : y ∈ ball x r) :
      infDist x (P : Set E) - r ≤ infDist y (P : Set E) := by
    have ht := infDist_le_infDist_add_dist (x := x) (y := y) (s := (P : Set E))
    have hd : dist x y < r := mem_ball'.mp hy
    linarith
  have hlower : ENNReal.ofReal ((infDist x (P : Set E) - r) ^ 2) * μ (ball x r) ≤
      ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_ball
    intro y hy
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq (hpoint y hy) 2)
  have hreal : (infDist x (P : Set E) - r) ^ 2 * ν ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact (mul_le_mul_right hmass _).trans (hlower.trans hcost)
  have hsq : (infDist x (P : Set E) - r) ^ 2 ≤ B / ν :=
    (le_div_iff₀ hν).mpr hreal
  have hlinear : infDist x (P : Set E) - r ≤ B / ν + 1 := by
    nlinarith [sq_nonneg (infDist x (P : Set E) - r - 1)]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem infDist_eq_norm_affine_residual
    (P : AffineSubspace ℝ E) [Nonempty P] {a : E} (ha : a ∈ P) (y : E) :
    infDist y (P : Set E) = ‖(y - a) - P.direction.starProjection (y - a)‖ := by
  rw [P.infDist_eq_norm_starProjection_orthogonal ha,
    Submodule.starProjection_orthogonal_val]

/-- An actual affine plane of the prescribed rank minimizes extended squared
distance on a positive-radius ball, for an arbitrary measure. The ball may have
infinite mass, and the minimum may be zero, finite positive, or infinite. -/
theorem Measure.exists_affineSubspace_minimizing_lintegral_infDist_sq_ball
    (μ : Measure E) (k : ℕ) (x : E) {r : ℝ}
    (hk : k ≤ Module.finrank ℝ E) (hr : 0 < r) :
    ∃ P : AffineSubspace ℝ E, (P : Set E).Nonempty ∧
      Module.finrank ℝ P.direction = k ∧
      ∀ Q : AffineSubspace ℝ E, (Q : Set E).Nonempty →
        Module.finrank ℝ Q.direction = k →
        (∫⁻ y in ball x r, ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ) ≤
          ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ := by
  classical
  let cost (P : AffineSubspace ℝ E) : ℝ≥0∞ :=
    ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
  let P₀ := AffineSubspace.mk' x (Submodule.span ℝ (range w))
  have hP₀ne : (P₀ : Set E).Nonempty := ⟨x, AffineSubspace.self_mem_mk' _ _⟩
  have hP₀dim : Module.finrank ℝ P₀.direction = k := by
    dsimp only [P₀]
    rw [AffineSubspace.direction_mk']
    simpa only [Fintype.card_fin] using finrank_span_eq_card hw
  by_cases hzero : μ (ball x r) = 0
  · refine ⟨P₀, hP₀ne, hP₀dim, ?_⟩
    intro Q _ _
    rw [Measure.restrict_eq_zero.mpr hzero]
    simp
  let C : Set ℝ≥0∞ := {v | ∃ P : AffineSubspace ℝ E,
    (P : Set E).Nonempty ∧ Module.finrank ℝ P.direction = k ∧ cost P = v}
  have hC : C.Nonempty := ⟨cost P₀, P₀, hP₀ne, hP₀dim, rfl⟩
  by_cases htop : sInf C = ∞
  · refine ⟨P₀, hP₀ne, hP₀dim, ?_⟩
    intro Q hQne hQdim
    have hQ : cost Q = ∞ := top_unique (htop ▸ sInf_le
      (show cost Q ∈ C from ⟨Q, hQne, hQdim, rfl⟩))
    change cost P₀ ≤ cost Q
    rw [hQ]
    exact le_top
  obtain ⟨u, hu, hlim, humem⟩ := exists_seq_tendsto_sInf hC (OrderBot.bddBelow C)
  have hevent : ∀ᶠ n in atTop, u n < ∞ :=
    hlim.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr htop))
  obtain ⟨N, hN⟩ := hevent.exists
  have hchoose (n : ℕ) : ∃ P : AffineSubspace ℝ E,
      (P : Set E).Nonempty ∧ Module.finrank ℝ P.direction = k ∧
        cost P = u (n + N) := humem (n + N)
  choose Ps hPsne hPsdim hPscost using hchoose
  let : ∀ n, Nonempty (Ps n) := fun n => (hPsne n).to_subtype
  let B : ℝ := (u N).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hBval : ENNReal.ofReal B = u N := ENNReal.ofReal_toReal hN.ne
  have hbound (n : ℕ) : cost (Ps n) ≤ ENNReal.ofReal B := by
    rw [hPscost n, hBval]
    exact hu (Nat.le_add_left N n)
  let ν : ℝ := (min (μ (ball x r)) 1).toReal
  have hνfin : min (μ (ball x r)) 1 ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hν : 0 < ν := ENNReal.toReal_pos
    (ne_of_gt (lt_min (bot_lt_iff_ne_bot.mpr hzero) zero_lt_one)) hνfin
  have hmass : ENNReal.ofReal ν ≤ μ (ball x r) := by
    rw [ENNReal.ofReal_toReal hνfin]
    exact min_le_left _ _
  let anchors (n : ℕ) : E := orthogonalProjection (Ps n) x
  have has (n : ℕ) : anchors n ∈ closedBall x (2 * r + B / ν + 1) := by
    rw [mem_closedBall']
    change dist x (orthogonalProjection (Ps n) x : E) ≤ _
    rw [dist_orthogonalProjection_eq_infDist]
    exact bounded_ball_offset_of_cost_le μ (Ps n) x hr hν hB hmass (hbound n)
  obtain ⟨V, hVdim, s, hs, hproj⟩ :=
    Submodule.exists_subsequence_tendsto_starProjection_of_finrank_eq
      (fun n => (Ps n).direction) hPsdim
  obtain ⟨a, _, t, ht, halim⟩ :=
    (isCompact_closedBall x (2 * r + B / ν + 1)).tendsto_subseq (fun n => has (s n))
  let P := AffineSubspace.mk' a V
  have hPne : (P : Set E).Nonempty := ⟨a, AffineSubspace.self_mem_mk' _ _⟩
  have hPdim : Module.finrank ℝ P.direction = k := by
    change Module.finrank ℝ (AffineSubspace.mk' a V).direction = k
    rw [AffineSubspace.direction_mk']
    exact hVdim
  have hproj' : Tendsto (fun n => (Ps (s (t n))).direction.starProjection) atTop
      (𝓝 V.starProjection) := hproj.comp ht.tendsto_atTop
  have ha' : Tendsto (fun n => anchors (s (t n))) atTop (𝓝 a) := halim
  have hpoint (y : E) :
      Tendsto (fun n => ENNReal.ofReal (infDist y (Ps (s (t n)) : Set E) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (infDist y (P : Set E) ^ 2))) := by
    have hv : Tendsto (fun n => y - anchors (s (t n))) atTop (𝓝 (y - a)) :=
      tendsto_const_nhds.sub ha'
    have happ : Tendsto
        (fun n => (Ps (s (t n))).direction.starProjection (y - anchors (s (t n))))
        atTop (𝓝 (V.starProjection (y - a))) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto
        (V.starProjection, y - a)).comp (hproj'.prodMk_nhds hv)
    have hnorm := ENNReal.tendsto_ofReal ((hv.sub happ).norm.pow 2)
    have heq (n : ℕ) : infDist y (Ps (s (t n)) : Set E) =
        ‖(y - anchors (s (t n))) -
          (Ps (s (t n))).direction.starProjection (y - anchors (s (t n)))‖ :=
      infDist_eq_norm_affine_residual _ (orthogonalProjection_mem x) y
    have heqP : infDist y (P : Set E) = ‖(y - a) - V.starProjection (y - a)‖ := by
      simpa only [P, AffineSubspace.direction_mk'] using
        infDist_eq_norm_affine_residual P (AffineSubspace.self_mem_mk' a V) y
    simpa only [heq, heqP] using hnorm
  have hcostlim : Tendsto (fun n => cost (Ps (s (t n)))) atTop (𝓝 (sInf C)) := by
    simpa only [hPscost, Function.comp_def] using
      ((hlim.comp (tendsto_add_atTop_nat N)).comp hs.tendsto_atTop).comp ht.tendsto_atTop
  have hmin : cost P ≤ sInf C := by
    calc
      cost P = ∫⁻ y in ball x r,
          liminf (fun n => ENNReal.ofReal (infDist y (Ps (s (t n)) : Set E) ^ 2))
            atTop ∂μ := by
        apply lintegral_congr
        intro y
        exact (hpoint y).liminf_eq.symm
      _ ≤ liminf (fun n => cost (Ps (s (t n)))) atTop := by
        apply lintegral_liminf_le
        intro n
        exact (ENNReal.continuous_ofReal.comp
          ((continuous_infDist_pt (Ps (s (t n)) : Set E)).pow 2)).measurable
      _ = sInf C := hcostlim.liminf_eq
  refine ⟨P, hPne, hPdim, ?_⟩
  intro Q hQne hQdim
  exact hmin.trans (sInf_le (show cost Q ∈ C from ⟨Q, hQne, hQdim, rfl⟩))

/-- The extended Jones-beta infimum on a positive-radius ball is attained
without a local finite-mass assumption. -/
theorem Measure.exists_affineSubspace_jonesBetaSq_eq_of_pos
    (μ : Measure E) (k : ℕ) (x : E) {r : ℝ}
    (hk : k ≤ Module.finrank ℝ E) (hr : 0 < r) :
    ∃ P : AffineSubspace ℝ E, (P : Set E).Nonempty ∧
      Module.finrank ℝ P.direction = k ∧
      (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
        (∫⁻ y in ball x r, ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ) =
        μ.jonesBetaSq k x r := by
  obtain ⟨P, hPne, hPdim, hmin⟩ :=
    μ.exists_affineSubspace_minimizing_lintegral_infDist_sq_ball k x hk hr
  refine ⟨P, hPne, hPdim, ?_⟩
  have hi : (⨅ (Q : AffineSubspace ℝ E) (_ : (Q : Set E).Nonempty)
      (_ : FiniteDimensional ℝ Q.direction) (_ : Module.finrank ℝ Q.direction = k),
      ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ) =
      ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ := by
    apply le_antisymm
    · exact iInf_le_of_le P (iInf_le_of_le hPne
        (iInf_le_of_le (inferInstance : FiniteDimensional ℝ P.direction)
          (iInf_le_of_le hPdim le_rfl)))
    exact le_iInf fun Q => le_iInf fun hQne => le_iInf fun _ =>
      le_iInf fun hQdim => hmin Q hQne hQdim
  rw [Measure.jonesBetaSq, hi]

end MeasureTheory
end
