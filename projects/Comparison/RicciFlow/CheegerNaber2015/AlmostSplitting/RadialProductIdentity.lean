/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ObservationCompactness

/-! # Radial comparison for a lifted scalar level on the original doubled ball -/

noncomputable section

open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.ScalarSplittingObservation

universe u

/-- A scalar edge in the source that nearly realizes its longitudinal
displacement. The sum of the allowed starting radius and travel is fixed. -/
structure CalibratedEdge {n : ℕ} {R δ : ℝ}
    (b : ScalarSplittingObservation.{u} n (2 * R) δ) (P D τ : ℝ) where
  start : b.M
  finish : b.M
  inside : dist start b.center ≤ P
  travel : dist start finish ≤ D
  calibrated : dist start finish ≤ |b.centered finish - b.centered start| + τ

/-- On the original finite doubled ball, radial transverse energy is almost
preserved along every nearly calibrated edge lying a fixed distance inside
the source domain. All tolerances are uniform over manifolds and ranks. -/
theorem exists_pos_radial_product_comparison (n : ℕ) (hn : 2 ≤ n) {P D R ε : ℝ}
    (hroom : P + D < 2 * R) (hε : 0 < ε) :
    ∃ θ > 0, ∀ {δ : ℝ}, δ ≤ θ → ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ)
      (a : CalibratedEdge b P D θ),
      |(dist a.finish b.center ^ 2 - (b.centered a.finish) ^ 2) -
        (dist a.start b.center ^ 2 - (b.centered a.start) ^ 2)| ≤ ε := by
  classical
  apply exists_pos_tolerance_of_sequences (fun b τ => CalibratedEdge b P D τ)
  intro δ τ hδ hτ b a
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let L := PointedUltralimit U (fun i => (b i).center)
  let o : L := PointedUltralimit.base U _
  let x : L := ⟨fun i => (a i).start, P, Eventually.of_forall fun i => (a i).inside⟩
  let z : L := ⟨fun i => (a i).finish, D + P, Eventually.of_forall fun i =>
    (dist_triangle _ (a i).start _).trans (add_le_add
      (show dist (a i).finish (a i).start ≤ D by rw [dist_comm]; exact (a i).travel)
      (a i).inside)⟩
  let v := limitCoordinate b U
  have hx : dist x o ≤ P := le_of_tendsto_of_tendsto' (PointedUltralimit.tendsto_dist x o)
    tendsto_const_nhds fun i => (a i).inside
  have hd : dist x z ≤ D := le_of_tendsto_of_tendsto' (PointedUltralimit.tendsto_dist x z)
    tendsto_const_nhds fun i => (a i).travel
  have hz := dist_triangle z x o
  rw [dist_comm z x] at hz
  have hD : 0 ≤ D := dist_nonneg.trans hd
  have hR : 0 < 2 * R := by linarith [dist_nonneg (x := x) (y := o)]
  have hDU := hδ.mono_left hU
  have hTU := hτ.mono_left hU
  have hvx := tendsto_centered_of_mem b U (by omega) hDU
    (show x ∈ ball o (2 * R) by change dist x o < _; linarith)
  have hvz := tendsto_centered_of_mem b U (by omega) hDU
    (show z ∈ ball o (2 * R) by change dist z o < _; linarith)
  have hvo : v o = 0 := by
    apply tendsto_nhds_unique (tendsto_centered_of_mem b U (by omega) hDU (mem_ball_self hR))
    simpa only [o, PointedUltralimit.base_point, centered_center] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0))
  have hdiff := (hvz.sub hvx).abs
  have hupper := le_of_tendsto_of_tendsto' (PointedUltralimit.tendsto_dist x z)
    (hdiff.add hTU) (fun i => (a i).calibrated)
  have hlower := le_of_tendsto_of_tendsto' hdiff
    ((PointedUltralimit.tendsto_dist x z).mul (tendsto_const_nhds.add hDU))
    (fun i => (b i).abs_centered_sub_le_of_room (by omega) (a i).start (a i).finish
      (by rw [dist_comm (b i).center]; linarith [(a i).inside, (a i).travel]))
  have hcal : dist x z = |v z - v x| := le_antisymm (by simpa using hupper)
    (by simpa using hlower)
  have he := (locally_scalar_product b U hn hU hDU).radial_calibrated
    (PointedUltralimit.exists_geodesic fun i => (b i).exists_segment (by omega))
    (x := x) (z := z) (by rw [dist_comm _ x]; linarith) hcal
  change dist o z ^ 2 - (v z - v o) ^ 2 = dist o x ^ 2 - (v x - v o) ^ 2 at he
  rw [hvo, sub_zero, sub_zero, dist_comm o z, dist_comm o x] at he
  have hf := ((((PointedUltralimit.tendsto_dist z o).pow 2).sub (hvz.pow 2)).sub
    (((PointedUltralimit.tendsto_dist x o).pow 2).sub (hvx.pow 2))).abs
  have h0 : |(dist z o ^ 2 - v z ^ 2) - (dist x o ^ 2 - v x ^ 2)| < ε := by
    rw [he, sub_self, abs_zero]; exact hε
  obtain ⟨i,hi⟩ := (hf.eventually_lt_const h0).exists
  exact ⟨i,hi.le⟩

end DifferentialGeometry.ScalarSplittingObservation
