/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.LocalScalarProducts
import RicciFlow.CheegerNaber2015.AlmostSplitting.UpperSupport
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Propagation of the local scalar product law along an interior segment

For a distant anchor use a short last portion of a minimizing segment to
the moving endpoint. The local product law produces a touching quadratic
upper bound for the distance, whose first variation cancels the Euclidean
coordinate variation. This requires no smoothness or uniqueness of geodesics.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The genuine transverse energy of an anchor and a point in a local
product coordinate. -/
def scalarTransverseEnergy (v : X → ℝ) (a z : X) : ℝ :=
  dist a z ^ 2 - (v z - v a) ^ 2

private theorem has_upper_support_of_last_segment
    {v : X → ℝ} {a : X} {z : unitInterval → X} {t : unitInterval} {w : ℝ}
    (hlin : ∀ s : unitInterval, v (z s) - v (z t) = ((s : ℝ) - t) * w)
    {c : X} {l : ℝ} (hl : 0 < l)
    (hd : dist c (z t) = l) (hac : dist a c = dist a (z t) - l)
    (hvc : dist a (z t) * (v (z t) - v c) = l * (v (z t) - v a))
    (hlocal : ∀ᶠ s in 𝓝 t, scalarTransverseEnergy v c (z s) =
      scalarTransverseEnergy v c (z t)) :
    HasZeroUpperSupportAt (fun s => scalarTransverseEnergy v a (z s)) t := by
  let D := dist a (z t)
  let A := v (z t) - v a
  let K := (v (z t) - v c) / l
  let Δ (s : ℝ) := (s - t) * w
  let B (s : ℝ) := D + K * Δ s + (Δ s) ^ 2 / (2 * l)
  let G (s : ℝ) := (B s) ^ 2 - (A + Δ s) ^ 2
  have hK : D * K = A := by
    dsimp [D, K, A]; field_simp; linarith only [hvc]
  have hΔ : Δ t = 0 := by simp [Δ]
  have hB : B t = D := by simp [B,hΔ]
  have hdt : HasDerivAt Δ w t := by
    simpa [Δ] using ((hasDerivAt_id (t : ℝ)).sub_const (t : ℝ)).mul_const w
  have hdb : HasDerivAt B (K * w) t := by
    simpa [B, hΔ, Pi.add_def] using
      ((hdt.const_mul K).const_add D).add ((hdt.pow 2).div_const (2 * l))
  have hdg := (hdb.pow 2).sub ((hdt.const_add A).pow 2)
  refine ⟨G, ?_, by simp [G, hΔ, hB, D, A, scalarTransverseEnergy], ?_⟩
  · convert hdg using 1
    simp [hΔ, hB]
    linarith only [show 2 * D * (K * w) = 2 * A * w by rw [← hK]; ring]
  filter_upwards [hlocal] with s hs
  have hlin' : v (z s) - v (z t) = Δ s := hlin s
  have he : v (z s) - v c = v (z t) - v c + Δ s := by linarith
  have he' : v (z s) - v a = A + Δ s := by dsimp [A]; linarith
  change dist c (z s) ^ 2 - _ = dist c (z t) ^ 2 - _ at hs
  rw [hd, he] at hs
  have hdc : 2 * l * (dist c (z s) - l) ≤ 2 * (v (z t) - v c) * Δ s + (Δ s) ^ 2 := by
    nlinarith only [hs, sq_nonneg (dist c (z s) - l)]
  have hbnd : dist a (z s) ≤ B s := by
    have htri := dist_triangle a c (z s)
    rw [hac] at htri
    dsimp [B, D, K]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left htri hl.le]
  change dist a (z s) ^ 2 - _ ≤ B s ^ 2 - _
  rw [he']
  exact sub_le_sub_right ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hbnd)).mpr hbnd) _

/-- The transverse squared distance to a fixed anchor is constant along a
calibrated segment as long as the segment, and minimizing paths from the
anchor to all its points, stay inside the domain. -/
theorem IsLocallyScalarProductCoordinateOn.calibrated_of_interior_geodesics
    {v : X → ℝ} {U : Set X} (h : IsLocallyScalarProductCoordinateOn v U)
    (a : X) {y z : X} (γ : Path y z)
    (hγ : ∀ s t, dist (γ s) (γ t) = dist s t * dist y z)
    (hU : ∀ t, γ t ∈ U) (hcal : dist y z = |v z - v y|)
    (hconn : ∀ t, ∃ σ : Path a (γ t),
      (∀ s q, dist (σ s) (σ q) = dist s q * dist a (γ t)) ∧ ∀ s, σ s ∈ U) :
    scalarTransverseEnergy v a z = scalarTransverseEnergy v a y := by
  let w := v z - v y
  have haf (s : unitInterval) : v (γ s) = v y + (s : ℝ) * w := by
    rw [h.affine_on_geodesic γ hγ hU]; dsimp [w]; ring
  have hlin (s t : unitInterval) : v (γ s) - v (γ t) = ((s : ℝ) - t) * w := by
    rw [haf, haf]; ring
  have hcal' (s t : unitInterval) : dist (γ s) (γ t) = |v (γ t) - v (γ s)| := by
    rw [hγ, hcal, hlin, abs_mul]
    change |(s : ℝ) - t| * |w| = |(t : ℝ) - s| * |w|
    rw [abs_sub_comm]
  let f (t : unitInterval) := scalarTransverseEnergy v a (γ t)
  have hcont : Continuous f := by
    have hv : Continuous (fun t => v (γ t)) := continuous_iff_continuousAt.mpr fun t =>
      (h.continuousAt_of_mem (hU t)).comp γ.continuous.continuousAt
    exact ((continuous_const.dist γ.continuous).pow 2).sub ((hv.sub continuous_const).pow 2)
  have hsup (t : unitInterval) : HasZeroUpperSupportAt f t := by
    obtain ⟨r,hr,hlocal⟩ := h (γ t) (hU t)
    by_cases hzero : dist a (γ t) = 0
    · have ha : a ∈ ball (γ t) r := by simpa [mem_ball, hzero] using hr
      have hv : v a = v (γ t) := dist_le_zero.mp (by
        simpa [hzero] using hlocal.lipschitz.dist_le_mul a ha (γ t) (mem_ball_self hr))
      have hf (s : unitInterval) : f s = 0 := by
        have he : dist a (γ s) = dist (γ t) (γ s) := by
          rw [dist_comm a, dist_comm (γ t)]
          exact PseudoMetricSpace.dist_eq_of_dist_zero _ hzero
        simp [f, scalarTransverseEnergy, he, hv, hcal' t s, sq_abs]
      exact ⟨fun _ => 0, hasDerivAt_const _ _, (hf t).symm,
        Eventually.of_forall fun s => (hf s).le⟩
    have hD := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
    obtain ⟨σ, hσ, hσU⟩ := hconn t
    let D := dist a (γ t)
    let q := min (r / (2 * D)) (1 / 2)
    have hD' : 0 < D := hD
    have hq : 0 < q := lt_min (by positivity) (by norm_num)
    have hq1 : q ≤ 1 := (min_le_right ..).trans (by norm_num)
    have hqr : q * D < r := by
      have hle := mul_le_mul_of_nonneg_right (min_le_left (r / (2 * D)) (1 / 2)) hD'.le
      change q * D ≤ _ at hle
      calc
        q * D ≤ r / (2 * D) * D := hle
        _ = r / 2 := by field_simp
        _ < r := by linarith
    let b : unitInterval := ⟨1 - q, sub_nonneg.mpr hq1, by linarith⟩
    let c := σ b
    have hd : dist c (γ t) = q * D := by
      have hh := hσ b 1
      rw [Path.target] at hh
      rw [hh]
      change |(1 - q) - 1| * D = _
      simp [abs_of_pos hq]
    have hac : dist a c = D - q * D := by
      have hh := hσ 0 b
      rw [Path.source] at hh
      rw [hh]
      change |0 - (1-q)| * D = _
      rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hq1)]
      ring
    have hvc : D * (v (γ t) - v c) = (q * D) * (v (γ t) - v a) := by
      have he := h.affine_on_geodesic σ hσ hσU b
      change v c = (1 - (1 - q)) * v a + (1 - q) * v (γ t) at he
      rw [he]; ring
    apply has_upper_support_of_last_segment (fun s => hlin s t) (mul_pos hq hD') hd hac hvc
    filter_upwards [γ.continuous.continuousAt.tendsto.eventually (ball_mem_nhds (γ t) hr)] with s hs
    exact hlocal.calibrated c (show dist c (γ t) < r by rwa [hd]) (γ t) (mem_ball_self hr)
      (γ s) hs (hcal' t s)
  simpa [f] using endpoint_eq_of_zero_upper_support hcont hsup

end Metric
