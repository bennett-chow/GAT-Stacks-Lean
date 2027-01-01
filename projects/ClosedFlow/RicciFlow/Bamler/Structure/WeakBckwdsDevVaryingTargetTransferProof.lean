/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartTransferCoreSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevEuclidPullbackHigherDerivProof

/-! # Child (T) of the chart transfer, split: jet bound and difference estimate

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The frozen statement is `WeakBckwdsDevVaryingTargetTransferStatement`
(`WeakBckwdsDevChartTransferCoreSplit.lean`).

**Refute note.** True as frozen. Only jets at points of `K` enter, and at `z₀ ∈ K` they are
determined by germs: `Aⱼ` is smooth near `z₀` and `Hⱼ` near `Aⱼ(z₀) ∈ B̄(0, ρ) ⊆ B(0, ρ + 1)`.
`Bⱼ = Aⱼ^* Hⱼ` is eventually nondegenerate at `z₀`, so near `z₀` (on a `j`-dependent
neighbourhood) `Aⱼ` is a local isometry `Bⱼ → Hⱼ` and `D²Aⱼ = Γ(Bⱼ) DAⱼ - Γ(Hⱼ)(Aⱼ)(DAⱼ, DAⱼ)`;
differentiating at `z₀` bounds every jet of `Aⱼ` at `z₀` by the jets of `Bⱼ` at `z₀`, of
`Hⱼ` at `Aⱼ(z₀)`, and `|DAⱼ(z₀)^{±1}|`, all eventually bounded uniformly on `K`. The
counterexamples `Hⱼ = 4δ, Aⱼ = id / 2` (no `Hⱼ → δ`) are excluded by the hypotheses.

The split:
* (J) `WeakBckwdsDevVaryingTargetJetBoundStatement`: under the hypotheses of (T), every jet
  of `Aⱼ` of order `m ≥ 1` is eventually bounded on `K`;
* (D) `WeakBckwdsDevVaryingTargetDifferenceStatement`: with bounded jets of `Aⱼ` at `K`, the
  coefficients of `Aⱼ^* Hⱼ - Aⱼ^* δ = (Hⱼ - δ)(Aⱼ)(DAⱼ, DAⱼ)` tend to `0` in every `C^p` on
  `K × B × B`.

`weakBckwdsDevVaryingTargetTransfer_of_children` proves the frozen statement over (J) and (D):
`Aⱼ^* δ - h = (Aⱼ^* Hⱼ - h) - (Aⱼ^* Hⱼ - Aⱼ^* δ)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- **Child (J): jet bounds for maps into a varying almost flat target** (Euclidean). The
hypotheses of (T); every derivative of `Aⱼ` of order `m ≥ 1` is eventually bounded on `K`.

*Why true.* See the module docstring: the local isometry equation
`D²Aⱼ = Γ(Bⱼ) DAⱼ - Γ(Hⱼ)(Aⱼ)(DAⱼ, DAⱼ)` near each `z₀ ∈ K`, differentiated at `z₀`, with
`|DAⱼ(z₀)| ≤ (sup h + 1)^{1/2}`, `|DAⱼ(z₀)⁻¹| ≤ (2/λ)^{1/2}` eventually, and the jets of `Bⱼ`
and `Hⱼ` eventually bounded (convergence to the smooth `h`, resp. `δ`). The constant of
`exists_isometry_jet_bound_of_finite_metric_bounds` is independent of the domain, so it may
be applied on `j`-dependent neighbourhoods after the normalisation `Aⱼ ∘ DAⱼ(z₀)⁻¹`.
`Hⱼ` is not assumed symmetric: apply the argument to its symmetrisation `Hⱼˢ`, whose pullback
is the symmetrisation of `Aⱼ^* Hⱼ` and still converges (to the symmetrisation of `h`, which
has the same diagonal `h(z, v, v)`). -/
def WeakBckwdsDevVaryingTargetJetBoundStatement : Prop :=
  ∀ (n : ℕ) (A : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (K W : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ), IsCompact K → IsOpen W → K ⊆ W →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (A j) W) →
    (∀ᶠ j in atTop, MapsTo (A j) W (Metric.closedBall 0 ρ)) →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) (Metric.ball 0 (ρ + 1))) →
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 (ρ + 1),
      ∀ a b : Fin n, ‖iteratedFDeriv ℝ m (fun z => H j z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) - if a = b then 1 else 0) y‖ ≤ ε) →
    (∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), ContDiffAt ℝ ∞ h q) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ h (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j q => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1) (fderiv ℝ (A j) q.1 q.2.2)) h) →
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (A j) z‖ ≤ C

/-- **Child (D): the difference of the pulled back targets is small** (Euclidean). If `Aⱼ` is
eventually smooth on `W ⊇ K` with `Aⱼ(W) ⊆ B̄(0, ρ)` and every jet of order `≥ 1` eventually
bounded on `K`, and `Hⱼ → δ` in every `C^m` on `B̄(0, ρ + 1)` (smooth on `B(0, ρ + 1)`), then
the coefficients of `Aⱼ^* Hⱼ - Aⱼ^* δ` tend to `0` in every `C^p` on `K × B × B`.

*Why true.* The difference is `Σₐ_b (Hⱼ,ab - δₐ_b)(Aⱼ z) (DAⱼ(z) u)ₐ (DAⱼ(z) v)_b`. By
Faà di Bruno the `C^p` norm of `(Hⱼ,ab - δₐ_b) ∘ Aⱼ` at `z ∈ K` is at most `p!` times the
`C^p` norm of `Hⱼ,ab - δₐ_b` on `B̄(0, ρ)` (which tends to `0`) times a power of the jet bounds
of `Aⱼ`; Leibniz bounds the products, the factors `(DAⱼ u)ₐ` having jets bounded by those of
`Aⱼ` since `|u|, |v| ≤ 1`. -/
def WeakBckwdsDevVaryingTargetDifferenceStatement : Prop :=
  ∀ (n : ℕ) (A : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (K W : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ), IsCompact K → IsOpen W → K ⊆ W →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (A j) W) →
    (∀ᶠ j in atTop, MapsTo (A j) W (Metric.closedBall 0 ρ)) →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) (Metric.ball 0 (ρ + 1))) →
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 (ρ + 1),
      ∀ a b : Fin n, ‖iteratedFDeriv ℝ m (fun z => H j z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) - if a = b then 1 else 0) y‖ ≤ ε) →
    (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (A j) z‖ ≤ C) →
    ∀ p : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ r : ℕ, r ≤ p →
      ∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ‖iteratedFDeriv ℝ r (fun q => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1)
        (fderiv ℝ (A j) q.1 q.2.2) - weakBckwdsDevEuclidPullbackCoord (A j) q) q‖ ≤ ε

/-- The pulled back target coefficients are smooth wherever the map is and the target is. -/
theorem weakBckwdsDevVaryingTarget_pull_contDiffAt {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hA : ContDiffAt ℝ ∞ A q.1) (hH : ContDiffAt ℝ ∞ H (A q.1)) (r : ℕ) :
    ContDiffAt ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => H (A q.1) (fderiv ℝ A q.1 q.2.1) (fderiv ℝ A q.1 q.2.2))
      q := by
  have hG : ContDiffAt ℝ r (fderiv ℝ A) q.1 :=
    hA.fderiv_right (by exact_mod_cast WbdHigherDeriv.nat_le_infty (r + 1))
  have hG' : ContDiffAt ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => fderiv ℝ A q.1) q := hG.comp q contDiffAt_fst
  have h1 : ContDiffAt ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => fderiv ℝ A q.1 q.2.1) q :=
    hG'.clm_apply (contDiffAt_fst.comp _ contDiffAt_snd)
  have h2 : ContDiffAt ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => fderiv ℝ A q.1 q.2.2) q :=
    hG'.clm_apply (contDiffAt_snd.comp _ contDiffAt_snd)
  have hHA : ContDiffAt ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => H (A q.1)) q :=
    ((hH.of_le (WbdHigherDeriv.nat_le_infty r)).comp q.1
      (hA.of_le (WbdHigherDeriv.nat_le_infty r))).comp q contDiffAt_fst
  exact (hHA.clm_apply h1).clm_apply h2

/-- **(T) over (J) and (D).** `Aⱼ^* δ - h = (Aⱼ^* Hⱼ - h) - (Aⱼ^* Hⱼ - Aⱼ^* δ)`. -/
theorem weakBckwdsDevVaryingTargetTransfer_of_children
    (hJ : WeakBckwdsDevVaryingTargetJetBoundStatement)
    (hD : WeakBckwdsDevVaryingTargetDifferenceStatement) :
    WeakBckwdsDevVaryingTargetTransferStatement := by
  intro n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv p
  have hjet := hJ n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv
  have hdiff := hD n A H K W ρ hK hW hKW hA hmap hH hHδ hjet p
  intro ε hε
  obtain ⟨k0, hk0⟩ := hconv p (ε / 2) (half_pos hε)
  obtain ⟨k1, hk1⟩ := eventually_atTop.1
    ((hdiff (ε / 2) (half_pos hε)).and (hA.and (hmap.and hH)))
  refine ⟨max k0 k1, fun k hk r hr ⟨z, u, v⟩ hq => ?_⟩
  obtain ⟨hdk, hAk, hmk, hHk⟩ := hk1 k (le_of_max_le_right hk)
  have hb1 := hk0 k (le_of_max_le_left hk) r hr (z, u, v) hq
  have hb2 := hdk r hr (z, u, v) hq
  have hq1 : z ∈ W := hKW hq.1
  have hAq : ContDiffAt ℝ ∞ (A k) z := hAk.contDiffAt (hW.mem_nhds hq1)
  have hHq : ContDiffAt ℝ ∞ (H k) (A k z) := by
    refine hHk.contDiffAt (Metric.isOpen_ball.mem_nhds ?_)
    have h0 := mem_closedBall_zero_iff.1 (hmk hq1)
    exact mem_ball_zero_iff.2 (by linarith)
  have hpull := weakBckwdsDevVaryingTarget_pull_contDiffAt (H := H k)
    (q := (z, u, v)) hAq hHq r
  have hcoord : ContDiffAt ℝ r (weakBckwdsDevEuclidPullbackCoord (A k)) (z, u, v) :=
    WbdHigherDeriv.coord_contDiffAt hAq r
  have hhq : ContDiffAt ℝ r h (z, u, v) := (hh _ hq).of_le (WbdHigherDeriv.nat_le_infty r)
  have hsplit : (fun y => weakBckwdsDevEuclidPullbackCoord (A k) y - h y) =
      (fun y => H k (A k y.1) (fderiv ℝ (A k) y.1 y.2.1) (fderiv ℝ (A k) y.1 y.2.2) - h y) -
      (fun y => H k (A k y.1) (fderiv ℝ (A k) y.1 y.2.1) (fderiv ℝ (A k) y.1 y.2.2) -
        weakBckwdsDevEuclidPullbackCoord (A k) y) := by
    funext y
    simp only [Pi.sub_apply]
    ring
  unfold mapDerivNorm at hb1 ⊢
  rw [hsplit, iteratedFDeriv_sub_apply (hpull.sub hhq) (hpull.sub hcoord)]
  refine (norm_sub_le _ _).trans ?_
  linarith

end RicciFlow.Bamler.Structure
