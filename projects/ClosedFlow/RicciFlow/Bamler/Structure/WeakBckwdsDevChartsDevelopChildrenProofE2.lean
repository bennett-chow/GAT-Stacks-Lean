/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofE1

/-! # Child (E2) of the derivative bounds, split: order one proved, higher orders open

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7295. The statement is `WeakBckwdsDevEuclidPullbackDerivBoundStatement`
(`WeakBckwdsDevChartsDevelopChildrenProofE.lean`).

* Order one is proved (`weakBckwdsDev_euclid_fderiv_bound`): `|DFⱼ(z) u|² = hⱼ(z, u, u)`,
  which is eventually within `1` of `h(z, u, u)`, bounded on the compact `K × B × B`.
* Orders `≥ 2` form the open child `WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement`
  (the Koszul/Christoffel induction).

`weakBckwdsDevEuclidPullbackDerivBound_of_higher` proves (E2) over that child, and
`weakBckwdsDevPullbackDerivBound_of_higher` the frozen (3E) over it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (E2′): Euclidean derivative bounds of order `≥ 2` from metric convergence**
(generic). The hypotheses of (E2); the conclusion for `m ≥ 2`.

*Why true.* Eventually `hⱼ(z, v, v) ≥ λ/2` on unit `v`, so `DFⱼ(z)` is invertible with
`|DFⱼ(z)⁻¹| ≤ (2/λ)^{1/2}`, and `|DFⱼ| ≤ C` (order one, proved). Differentiating
`⟨∂ₐF, ∂_bF⟩ = hⱼ,ab` gives Koszul's identity `⟨∂ₐ∂_bF, ∂_cF⟩ = ½(∂ₐh_bc + ∂_bh_ac - ∂_ch_ab)`,
hence `|D²Fⱼ| ≤ C |DFⱼ⁻¹| |Dhⱼ|`; differentiating it `m` more times expresses
`⟨D^{m+2}F, DF⟩` through `D^{≤ m+1}hⱼ` and `⟨D^{i+2}F, D^{m+1-i}F⟩` with `i < m`, so induction
bounds every order. `D^r hⱼ` is eventually within `1` of `D^r h`, bounded on the compact
`K × B × B` by smoothness of `h`. Only the jets at points of `K` enter. -/
def WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement : Prop :=
  ∀ (n : ℕ) (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
    (∀ᶠ j in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (F j) z) →
    (∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), ContDiffAt ℝ ∞ h q) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 →
      lam * ‖v‖ ^ 2 ≤ h (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j => weakBckwdsDevEuclidPullbackCoord (F j)) h) →
    ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (F j) z‖ ≤ C

/-- **Order one.** If the coefficients `⟨DFⱼ ·, DFⱼ ·⟩` converge uniformly on `K × B × B` to a
function `h` continuous there, with `K` compact, then `|DFⱼ|` is eventually bounded on `K`. -/
theorem weakBckwdsDev_euclid_fderiv_bound {n : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hh : ContinuousOn h (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hconv : MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) 0
      (fun j => weakBckwdsDevEuclidPullbackCoord (F j)) h) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ 1 (F j) z‖ ≤ C := by
  have hQ : IsCompact (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨Ch, hCh⟩ := hQ.exists_bound_of_continuousOn hh
  obtain ⟨k0, hk0⟩ := hconv 1 one_pos
  refine ⟨Real.sqrt (Ch + 1), eventually_atTop.2 ⟨k0, fun k hk z hz => ?_⟩⟩
  rw [norm_iteratedFDeriv_one]
  -- unit vectors
  have hunit : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 →
      ‖fderiv ℝ (F k) z u‖ ≤ Real.sqrt (Ch + 1) := by
    intro u hu
    have hq : (z, u, u) ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ⟨hz, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hu⟩
    have hb := hk0 k hk 0 le_rfl _ hq
    unfold mapDerivNorm at hb
    rw [norm_iteratedFDeriv_zero] at hb
    have hc : weakBckwdsDevEuclidPullbackCoord (F k) (z, u, u) = ‖fderiv ℝ (F k) z u‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    have hb' : |weakBckwdsDevEuclidPullbackCoord (F k) (z, u, u) - h (z, u, u)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact hb
    have hCh' : |h (z, u, u)| ≤ Ch := by
      rw [← Real.norm_eq_abs]
      exact hCh _ hq
    have h1 : weakBckwdsDevEuclidPullbackCoord (F k) (z, u, u) ≤ h (z, u, u) + 1 := by
      linarith [(abs_le.1 hb').2]
    have h2 : h (z, u, u) ≤ Ch := (abs_le.1 hCh').2
    have h3 : ‖fderiv ℝ (F k) z u‖ ^ 2 ≤ Ch + 1 := by linarith
    have := Real.abs_le_sqrt h3
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hv' : fderiv ℝ (F k) z v = ‖v‖ • fderiv ℝ (F k) z (‖v‖⁻¹ • v) := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hv', norm_smul, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hunit _ hu) hn.le

/-- **(E2) over (E2′).** Order one is `weakBckwdsDev_euclid_fderiv_bound`. -/
theorem weakBckwdsDevEuclidPullbackDerivBound_of_higher
    (hE2' : WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement) :
    WeakBckwdsDevEuclidPullbackDerivBoundStatement := by
  intro n F h K hK hsm hh hpos hconv m hm
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    exact weakBckwdsDev_euclid_fderiv_bound hK
      (fun q hq => (hh q hq).continuousAt.continuousWithinAt) (hconv 0)
  · exact hE2' n F h K hK hsm hh hpos hconv m hm2

/-- **The frozen (3E) over (E2′).** (E1) is proved (`weakBckwdsDevLimitCoordRegular`). -/
theorem weakBckwdsDevPullbackDerivBound_of_higher
    (hE2' : WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement) :
    WeakBckwdsDevPullbackDerivBoundStatement.{u} :=
  weakBckwdsDevPullbackDerivBound_of_children weakBckwdsDevLimitCoordRegular
    (weakBckwdsDevEuclidPullbackDerivBound_of_higher hE2')

end RicciFlow.Bamler.Structure
