/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarSplittingObservation
import RicciFlow.CheegerNaber2015.AlmostSplitting.ShiftedBalls

/-! # The local metric product identities of vanishing original splitting observations -/

noncomputable section

open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

namespace ScalarSplittingObservation

/-- Arbitrarily accurate scalar product maps are available around every center
with a fixed interior buffer in the original finite-radius observation ball. -/
theorem exists_pos_local_product_tolerance (n : ℕ) (hn : 2 ≤ n) {P T S ε : ℝ}
    (hP : 0 < P) (hT : 0 < T) (hroom : P + 40 * T ≤ S) (hε : 0 < ε) :
    ∃ θ > 0, ∀ {δ : ℝ}, δ ≤ θ → ∀ b : ScalarSplittingObservation.{u} n S δ,
      ∀ w ∈ closedBall b.center P, HasScalarProductApproximation b.boundedCoordinate w T ε := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  obtain ⟨d,hd,hd1,hprod⟩ := exists_pos_scalar_product_distortion_tolerance.{u} n hn hT hε
  obtain ⟨τ,hτ,hrestrict⟩ := exists_pos_shifted_ball_splitting_restriction.{u} (I := 𝓡 n)
    hP (show 0 < 40 * T by positivity) hroom hd
  refine ⟨min d τ, lt_min hd hτ, ?_⟩
  intro δ hδ b w hw
  have hδd := hδ.trans (min_le_left d τ)
  have hδ1 := hδd.trans hd1
  have hweak : RicciBoundedBelow b.metric (-((n - 1 : ℕ) : ℝ)) := by
    simpa using RicciBoundedBelow.mono_deficit hδ1 b.ricci
  have hsplit := hrestrict b.complete (o := b.center) (k := b.rank) (f := b.tuple)
    (by apply ricciBoundedBelowOn_of_global; simpa using hweak)
    (b.splitting.mono (hδ.trans (min_le_right d τ))) w
    ((b.mem_riemannianClosedBall_iff hP.le).mpr hw)
  obtain ⟨π, _, _, hdist⟩ := hprod b.M b.metric b.complete w
    (RicciBoundedBelow.mono_deficit hδd b.ricci) hsplit b.component
  have hmem (x : b.M) (hx : x ∈ ball w T) : x ∈ riemannianClosedBallOf b.metric w T :=
    (b.mem_riemannianClosedBall_iff hT.le).mpr hx.le
  let F (x : b.M) := if hx : x ∈ ball w T then (π ⟨x, hmem x hx⟩).val else w
  have hsub : ball w T ⊆ ball b.center S := by
    intro x hx
    have h := dist_triangle x w b.center
    change dist w b.center ≤ P at hw
    change dist x w < T at hx
    change dist x b.center < S
    linarith
  refine ⟨F, ?_⟩
  intro x hx y hy
  have he := hdist ⟨x,hmem x hx⟩ ⟨y,hmem y hy⟩
  rw [b.boundedCoordinate_eq (by omega) hδ1 (hsub hx),
    b.boundedCoordinate_eq (by omega) hδ1 (hsub hy)]
  have hdxy (a c : b.M) : (riemannianEDistOf b.metric a c).toReal = dist a c := rfl
  simpa only [F, dite_eq_left hx, dite_eq_left hy, centered, hdxy, sub_sub_sub_cancel_right]
    using he

variable {n : ℕ} {S : ℝ} {δ : ℕ → ℝ} (b : ∀ i, ScalarSplittingObservation.{u} n S (δ i))
    (U : Ultrafilter ℕ)

/-- The canonical bounded ultralimit of the scalar coordinates. -/
def limitCoordinate (x : PointedUltralimit U (fun i => (b i).center)) : ℝ :=
  limUnder (U : Filter ℕ) (fun i => (b i).boundedCoordinate (x.point i))

theorem tendsto_boundedCoordinate (x : PointedUltralimit U (fun i => (b i).center)) :
    Tendsto (fun i => (b i).boundedCoordinate (x.point i)) U (𝓝 (limitCoordinate b U x)) :=
  tendsto_limUnder_of_ultrafilter_bounded U _ ⟨2 * S,
    Eventually.of_forall fun i => (b i).abs_boundedCoordinate (x.point i)⟩

/-- At every point strictly in the original observation ball, its centered
coordinate agrees with the ultralimit of the literal harmonic coordinates. -/
theorem tendsto_centered_of_mem (hn : 0 < n) (hδ : Tendsto δ U (𝓝 0))
    {x : PointedUltralimit U (fun i => (b i).center)}
    (hx : x ∈ ball (PointedUltralimit.base U (fun i => (b i).center)) S) :
    Tendsto (fun i => (b i).centered (x.point i)) U (𝓝 (limitCoordinate b U x)) := by
  apply (tendsto_boundedCoordinate b U x).congr'
  filter_upwards [hδ.eventually_lt_const zero_lt_one,
    (PointedUltralimit.tendsto_dist x (PointedUltralimit.base U _)).eventually_lt_const hx]
      with i hdi hxi
  exact (b i).boundedCoordinate_eq hn hdi.le hxi

/-- A sequence of splitting maps on a fixed finite original ball gives a
genuine locally scalar product coordinate on the full open limit ball. -/
theorem locally_scalar_product (hn : 2 ≤ n) (hU : (U : Filter ℕ) ≤ atTop)
    (hδ : Tendsto δ U (𝓝 0)) :
    IsLocallyScalarProductCoordinateOn (limitCoordinate b U)
      (ball (PointedUltralimit.base U (fun i => (b i).center)) S) := by
  intro w hw
  let o := PointedUltralimit.base U (fun i => (b i).center)
  let P := (dist w o + S) / 2
  let T := (S - P) / 40
  have hwS : dist w o < S := hw
  have hP : 0 < P := by dsimp [P]; linarith [dist_nonneg (x := w) (y := o)]
  have hwP : dist w o < P := by dsimp [P]; linarith
  have hT : 0 < T := by dsimp [T,P]; linarith
  refine ⟨T,hT,isScalarProductCoordinateOn_ultralimit_ball hU w _ _
    (tendsto_boundedCoordinate b U) hT ?_⟩
  intro ε hε
  obtain ⟨θ,hθ,hgood⟩ := exists_pos_local_product_tolerance.{u} n hn
    hP hT (show P + 40 * T ≤ S by dsimp [T]; linarith) hε
  filter_upwards [hδ.eventually_lt_const hθ,
    (PointedUltralimit.tendsto_dist w o).eventually_lt_const hwP] with i hdi hwi
  exact hgood hdi.le (b i) (w.point i) hwi.le

end ScalarSplittingObservation
end DifferentialGeometry
