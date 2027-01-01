/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularityLocalBarrier
import RicciFlow.Analysis.Heat.InitialRegularityLocalCascade
import RicciFlow.Analysis.Heat.InitialRegularityLocalCorrector
import RicciFlow.Analysis.Heat.InitialRegularityLocalRescale
import RicciFlow.Analysis.Parabolic.LocalCylinder.TimeJetSpatialBound

/-!
# Local regularity up to the initial time in coordinates

Let `w` solve `∂_t w = Σ A^{ij} ∂_i ∂_j w + drift · ∇w` classically on `(t₀, t₁) × U` (`U` open in
`ℝ^N`), be continuous on `[t₀, t₁] × B̄(y₀, R)` and have a smooth initial slice `w(t₀, ·)`, where
the coefficients are smooth in space up to `t₀`, uniformly elliptic, bounded with their spatial
derivatives up to order 20, and Lipschitz in time from `t₀`. Then near `(t₀, y₀)`:

- (C1) the spatial differential `D(s, y) = D_y w(s, y)` exists for `s ∈ [t₀, t₀ + δ)`,
  `y ∈ B(y₀, ε)`, and is jointly continuous there;
- (C2) `y ↦ ∂_s w(s, y)` is `L`-Lipschitz on `B(y₀, ε)`, uniformly for `s ∈ (t₀, t₀ + δ)`.

## Proof

1. `Φ = timeCorrector`: `w(t₀) + (t - t₀) L_{t₀} w(t₀)` solves the equation up to `O(t - t₀)`.
2. `v = w - Φ` has zero initial data and source `O(t - t₀)`; the quartic barrier gives
   `|v| ≤ C (t - t₀)²` (`abs_le_of_quartic_barrier`).
3. The scale-invariant interior jet bounds at scale `√(t - t₀)` give
   `‖D^k w(t)‖ ≤ C_k (t - t₀)^{-k/2}` (`norm_iteratedFDeriv_le_of_rescaled_jets`).
4. With `σ = (t - t₀)^{1/10}`, the interpolation cascade gives `‖Dv‖ ≤ E₁ σ^12 ≤ E₁ (t - t₀)`,
   `‖D²v‖ ≤ E₂`, `‖D³v‖ ≤ E₃` (`norm_iteratedFDeriv_le_of_cascade`).
5. (C1) follows from `D_y w = D_y Φ + D_y v` with `D_y Φ` jointly continuous and
   `‖D_y v‖ ≤ E₁ (t - t₀)`. (C2) follows from the bound on the spatial derivative of
   `∂_t w = L_t w` in terms of `‖D^j w‖`, `j ≤ 3`, applied to the right-hand side `L_t w`
   (`norm_iteratedFDeriv_coordinateEvolution_le`), and the mean value inequality.

## Main results

- `exists_uniform_bound_iteratedFDeriv`: uniform bounds of finitely many derivatives on a compact.
- `coordinate_initial_regularity`: (C1) and (C2).
-/

open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat.InitialRegularityLocal

open RicciFlow.Analysis.Parabolic.LocalCylinder

private theorem natCast_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)

section Bounds

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A function smooth on an open set has derivatives of all orders `≤ n` uniformly bounded on
every compact subset. -/
theorem exists_uniform_bound_iteratedFDeriv {f : V → F} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) (n : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ k ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ k f y‖ ≤ B := by
  have hone : ∀ k : ℕ, ∃ B, ∀ y ∈ K, ‖iteratedFDeriv ℝ k f y‖ ≤ B := by
    intro k
    have hc : ContinuousOn (iteratedFDeriv ℝ k f) U := by
      have h := hf.continuousOn_iteratedFDerivWithin (m := k)
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) hU.uniqueDiffOn
      exact h.congr fun y hy => (iteratedFDerivWithin_of_isOpen k hU hy).symm
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
    exact ⟨B, hB⟩
  induction n with
  | zero =>
    obtain ⟨B, hB⟩ := hone 0
    refine ⟨max B 0, le_max_right _ _, fun k hk y hy => ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact (hB y hy).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨B₁, hB₁0, hB₁⟩ := ih
    obtain ⟨B₂, hB₂⟩ := hone (n + 1)
    refine ⟨max B₁ B₂, hB₁0.trans (le_max_left _ _), fun k hk y hy => ?_⟩
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (hB₁ k (Nat.lt_succ_iff.mp h) y hy).trans (le_max_left _ _)
    · obtain rfl : k = n + 1 := le_antisymm hk h
      exact (hB₂ y hy).trans (le_max_right _ _)

/-- The spatial differential of a jointly smooth function of `(t, y)` on an open set is jointly
continuous there. -/
theorem continuousOn_fderiv_slice {f : ℝ → V → F} {W : Set (ℝ × V)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) W) :
    ContinuousOn (fun q : ℝ × V => fderiv ℝ (f q.1) q.2) W := by
  have heq : ∀ q ∈ W, fderiv ℝ (f q.1) q.2 =
      (fderiv ℝ (Function.uncurry f) q).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
    intro q hq
    have hd : DifferentiableAt ℝ (Function.uncurry f) q :=
      (hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  refine ContinuousOn.congr ?_ heq
  exact (hf.continuousOn_fderiv_of_isOpen hW (by simp)).clm_comp continuousOn_const

end Bounds

variable {N : ℕ}

/-- **Local regularity up to the initial time, in coordinates.** See the module docstring. The
equation holds classically on `(t₀, t₁) × U`; the coefficients are smooth in space on `U` for
every `t ∈ [t₀, t₁]`, symmetric and `ell`-elliptic, with spatial derivatives up to order 20
bounded by `K`, and `Λ`-Lipschitz in time from `t₀`, on `[t₀, t₁] × B̄(y₀, R)`; `w` is continuous
on `[t₀, t₁] × B̄(y₀, R)`, jointly smooth on `(t₀, t₁) × U`, and `w(t₀, ·)` is smooth on `U`. -/
theorem coordinate_initial_regularity {t₀ t₁ R ell K Λ : ℝ} (ht₀₁ : t₀ < t₁) (hR : 0 < R)
    (hell : 0 < ell) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {y₀ : EuclideanSpace ℝ (Fin N)} (hRU : closedBall y₀ R ⊆ U)
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hAsm : ∀ t ∈ Icc t₀ t₁, ∀ i j, ContDiffOn ℝ ∞ (fun y => A t y i j) U)
    (hdsm : ∀ t ∈ Icc t₀ t₁, ContDiffOn ℝ ∞ (drift t) U)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, (A t y).IsHermitian)
    (hellip : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ ξ : Fin N → ℝ,
      ell * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A t y i j * ξ i * ξ j)
    (hAK : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ j ≤ 20, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) y‖ ≤ K)
    (hdK : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ j ≤ 20,
      ‖iteratedFDeriv ℝ j (drift t) y‖ ≤ K)
    (hAL : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ i j,
      |A t y i j - A t₀ y i j| ≤ Λ * (t - t₀))
    (hdL : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ‖drift t y - drift t₀ y‖ ≤ Λ * (t - t₀))
    (w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hwc : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ closedBall y₀ R))
    (hws : ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo t₀ t₁ ×ˢ U))
    (hw0 : ContDiffOn ℝ ∞ (w t₀) U)
    (hPDE : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ U,
      HasDerivAt (fun s => w s y) (coordinateGenerator (A t) (drift t) (w t) y) t) :
    ∃ δ > 0, ∃ ε > 0, ∃ L : ℝ,
      ∃ D : ℝ → EuclideanSpace ℝ (Fin N) → StrongDual ℝ (EuclideanSpace ℝ (Fin N)),
      ε ≤ R ∧ t₀ + δ < t₁ ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) => D q.1 q.2)
        (Ico t₀ (t₀ + δ) ×ˢ ball y₀ ε) ∧
      (∀ s ∈ Ico t₀ (t₀ + δ), ∀ y ∈ ball y₀ ε, HasFDerivAt (w s) (D s y) y) ∧
      ∀ s ∈ Ioo t₀ (t₀ + δ), ∀ y ∈ ball y₀ ε, ∀ y' ∈ ball y₀ ε,
        |deriv (fun r => w r y) s - deriv (fun r => w r y') s| ≤ L * ‖y - y'‖ := by
  classical
  set e := EuclideanSpace.basisFun (Fin N) ℝ with he
  set t₂ := (t₀ + t₁) / 2 with ht₂
  have ht₀₂ : t₀ < t₂ := by rw [ht₂]; linarith
  have ht₂₁ : t₂ < t₁ := by rw [ht₂]; linarith
  have hIcc₂ : Icc t₀ t₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl ht₂₁.le
  set ρ := min (R / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hR) (by norm_num)
  have hρR : 2 * ρ ≤ R := by
    have := min_le_left (R / 2) (1 / 2); rw [← hρdef] at this; linarith
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hball : ∀ y₁ ∈ closedBall y₀ ρ, ∀ r ≤ ρ, closedBall y₁ r ⊆ closedBall y₀ R := by
    intro y₁ hy₁ r hr z hz
    rw [mem_closedBall] at hy₁ hz ⊢
    linarith [dist_triangle z y₁ y₀]
  -- zeroth order coefficient bounds
  have hA0 : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ i j, |A t y i j| ≤ K := by
    intro t ht y hy i j
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hAK t ht y hy 0 (by norm_num) i j
  have hd0 : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ‖drift t y‖ ≤ K := by
    intro t ht y hy
    simpa only [norm_iteratedFDeriv_zero] using hdK t ht y hy 0 (by norm_num)
  have hPSD : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, (A t y).PosSemidef := by
    intro t ht y hy
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hsymm t ht y hy)
    intro z
    have hpos : 0 ≤ ∑ i, ∑ j, A t y i j * z i * z j :=
      (mul_nonneg hell.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans
        (hellip t ht y hy z)
    simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc,
      mul_left_comm] using hpos
  -- the corrector and the remainder
  set Φ := timeCorrector A drift t₀ (w t₀) with hΦdef
  have hΦs : ContDiffOn ℝ ∞ (Function.uncurry Φ) (univ ×ˢ U) :=
    contDiffOn_timeCorrector hU (hAsm t₀ ⟨le_rfl, ht₀₁.le⟩) (hdsm t₀ ⟨le_rfl, ht₀₁.le⟩) hw0
  obtain ⟨C₁, hC₁, hcorr⟩ := exists_abs_cylinderOperator_timeCorrector_le (t₁ := t₂) ht₀₂ hK hΛ
    hU hRU A drift (hAsm t₀ ⟨le_rfl, ht₀₁.le⟩) (hdsm t₀ ⟨le_rfl, ht₀₁.le⟩) hw0
    (fun t ht => hA0 t (hIcc₂ ht)) (fun t ht => hd0 t (hIcc₂ ht))
    (fun t ht => hAL t (hIcc₂ ht)) (fun t ht => hdL t (hIcc₂ ht))
  set v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t y => w t y - Φ t y with hvdef
  -- slices
  have hwslice : ∀ t ∈ Ioo t₀ t₁, ContDiffOn ℝ ∞ (w t) U := fun t ht =>
    hws.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨ht, hy⟩)
  have hΦslice : ∀ t, ContDiffOn ℝ ∞ (Φ t) U := fun t =>
    hΦs.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨mem_univ _, hy⟩)
  have hΦtime : ∀ t y, HasDerivAt (fun s => Φ s y)
      (coordinateGenerator (A t₀) (drift t₀) (w t₀) y) t := by
    intro t y
    have h := ((hasDerivAt_id' t).sub_const t₀).mul_const
      (coordinateGenerator (A t₀) (drift t₀) (w t₀) y)
    simpa only [one_mul, hΦdef, timeCorrector] using h.const_add (w t₀ y)
  have hv0 : ∀ y, v t₀ y = 0 := fun y => by simp [hvdef, hΦdef, timeCorrector]
  -- compact bounds
  have hcyl : IsCompact (Icc t₀ t₁ ×ˢ closedBall y₀ R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hΦcont : ContinuousOn (Function.uncurry Φ) (Icc t₀ t₁ ×ˢ closedBall y₀ R) :=
    hΦs.continuousOn.mono (prod_mono (subset_univ _) hRU)
  have hvc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) => v p.1 p.2)
      (Icc t₀ t₁ ×ˢ closedBall y₀ R) := hwc.sub hΦcont
  obtain ⟨Mw₀, hMw₀⟩ := hcyl.exists_bound_of_continuousOn hwc
  obtain ⟨Mv₀, hMv₀⟩ := hcyl.exists_bound_of_continuousOn hvc
  set Mw := max Mw₀ 0 with hMwdef
  set Mv := max Mv₀ 0 with hMvdef
  have hMw0 : 0 ≤ Mw := le_max_right _ _
  have hMv0 : 0 ≤ Mv := le_max_right _ _
  have hMw : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, |w t y| ≤ Mw := fun t ht y hy =>
    ((Real.norm_eq_abs _).symm.le.trans (hMw₀ (t, y) ⟨ht, hy⟩)).trans (le_max_left _ _)
  have hMv : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, |v t y| ≤ Mv := fun t ht y hy =>
    ((Real.norm_eq_abs _).symm.le.trans (hMv₀ (t, y) ⟨ht, hy⟩)).trans (le_max_left _ _)
  -- the equation for `w` and the source of `v` on `[t₀, t₂]`
  have hcylw : ∀ t ∈ Ioc t₀ t₂, ∀ x ∈ U, cylinderOperator t₀ t₂ e A drift w t x = 0 := by
    intro t ht x hx
    have htI : t ∈ Ioo t₀ t₁ := ⟨ht.1, ht.2.trans_lt ht₂₁⟩
    unfold cylinderOperator
    rw [(hPDE t htI x hx).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc ht₀₂) t ⟨ht.1.le, ht.2⟩)]
    simp only [coordinateGenerator, he]
    ring
  have hvsplit : v = fun s y => w s y + -Φ s y := by
    funext s y
    simp only [hvdef]
    ring
  have hcylv : ∀ t ∈ Ioc t₀ t₂, ∀ x ∈ U, cylinderOperator t₀ t₂ e A drift v t x =
      -cylinderOperator t₀ t₂ e A drift Φ t x := by
    intro t ht x hx
    have htI : t ∈ Ioo t₀ t₁ := ⟨ht.1, ht.2.trans_lt ht₂₁⟩
    have hwx : ContDiffAt ℝ 2 (w t) x :=
      ((hwslice t htI).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hΦx : ContDiffAt ℝ 2 (fun y => -Φ t y) x :=
      ((hΦslice t).contDiffAt (hU.mem_nhds hx)).neg.of_le (by simp)
    rw [hvsplit, cylinderOperator_add t₀ t₂ _ A drift w (fun s y => -Φ s y) t x
      (hPDE t htI x hx).differentiableAt.differentiableWithinAt
      (hΦtime t x).neg.differentiableAt.differentiableWithinAt hwx hΦx,
      cylinderOperator_neg, hcylw t ht x hx, zero_add]
  -- the barrier
  set C₂ := Mv / ρ ^ 4 * barrierCoeffB N K + C₁ with hC₂def
  have hC₂ : 0 ≤ C₂ := by
    have := barrierCoeffB_nonneg N hK
    positivity
  have hbar : ∀ y₁ ∈ closedBall y₀ ρ, ∀ t ∈ Icc t₀ t₂, |v t y₁| ≤ C₂ * (t - t₀) ^ 2 := by
    intro y₁ hy₁
    have hsub : closedBall y₁ ρ ⊆ closedBall y₀ R := hball y₁ hy₁ ρ le_rfl
    have hsubb : ball y₁ ρ ⊆ closedBall y₀ R := ball_subset_closedBall.trans hsub
    refine abs_le_of_quartic_barrier ht₀₂ hρ (hρ1.trans (by norm_num)) hK hC₁ y₁ A drift v
      (fun t ht x hx => hPSD t (hIcc₂ ⟨ht.1.le, ht.2⟩) x (hsubb hx))
      (fun t ht x hx => hA0 t (hIcc₂ ⟨ht.1.le, ht.2⟩) x (hsubb hx))
      (fun t ht x hx => hd0 t (hIcc₂ ⟨ht.1.le, ht.2⟩) x (hsubb hx))
      (hvc.mono (prod_mono hIcc₂ hsub)) (fun x _ => hv0 x)
      (fun t ht x hx => hMv t (hIcc₂ ht) x (hsub hx)) ?_ ?_ ?_
    · intro t ht x hx
      have htI : t ∈ Ioo t₀ t₁ := ⟨ht.1, ht.2.trans_lt ht₂₁⟩
      exact ((hPDE t htI x (hRU (hsubb hx))).sub (hΦtime t x)).differentiableAt
        |>.differentiableWithinAt
    · intro t ht x hx
      have htI : t ∈ Ioo t₀ t₁ := ⟨ht.1, ht.2.trans_lt ht₂₁⟩
      have hxU : x ∈ U := hRU (hsubb hx)
      exact (((hwslice t htI).sub (hΦslice t)).contDiffAt (hU.mem_nhds hxU)).of_le (by simp)
    · intro t ht x hx
      have hxR := hsubb hx
      rw [hcylv t ht x (hRU hxR), abs_neg]
      exact hcorr t ⟨ht.1.le, ht.2⟩ x hxR
  -- bounds on the derivatives of the corrector
  set a₁ := coordinateGenerator (A t₀) (drift t₀) (w t₀) with ha₁def
  have ha₁s : ContDiffOn ℝ ∞ a₁ U := contDiffOn_coordinateGenerator hU
    (hAsm t₀ ⟨le_rfl, ht₀₁.le⟩) (hdsm t₀ ⟨le_rfl, ht₀₁.le⟩) hw0
  obtain ⟨Bw, hBw0, hBw⟩ :=
    exists_uniform_bound_iteratedFDeriv hU hw0 (isCompact_closedBall y₀ R) hRU 20
  obtain ⟨Ba, hBa0, hBa⟩ :=
    exists_uniform_bound_iteratedFDeriv hU ha₁s (isCompact_closedBall y₀ R) hRU 20
  set P := Bw + (t₁ - t₀) * Ba with hPdef
  have hP0 : 0 ≤ P := by
    have : 0 ≤ t₁ - t₀ := by linarith
    positivity
  have hP : ∀ t ∈ Icc t₀ t₁, ∀ k ≤ 20, ∀ y ∈ closedBall y₀ R,
      ‖iteratedFDeriv ℝ k (Φ t) y‖ ≤ P := by
    intro t ht k hk y hy
    have hyU := hRU hy
    have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
    have hΦeq : Φ t = w t₀ + (t - t₀) • a₁ := by
      funext z
      simp only [hΦdef, timeCorrector, ha₁def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ContDiffAt ℝ k (w t₀) y := (hw0.contDiffAt (hU.mem_nhds hyU)).of_le hk'
    have h2 : ContDiffAt ℝ k a₁ y := (ha₁s.contDiffAt (hU.mem_nhds hyU)).of_le hk'
    have h3 : ContDiffAt ℝ k ((t - t₀) • a₁) y := h2.const_smul (t - t₀)
    rw [hΦeq, iteratedFDeriv_add_apply h1 h3, iteratedFDeriv_const_smul_apply h2]
    have htt : |t - t₀| ≤ t₁ - t₀ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    calc ‖iteratedFDeriv ℝ k (w t₀) y + (t - t₀) • iteratedFDeriv ℝ k a₁ y‖
        ≤ ‖iteratedFDeriv ℝ k (w t₀) y‖ + |t - t₀| * ‖iteratedFDeriv ℝ k a₁ y‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Bw + (t₁ - t₀) * Ba :=
          add_le_add (hBw k hk y hy) (mul_le_mul htt (hBa k hk y hy) (norm_nonneg _)
            (by linarith))
  -- interior jet bounds at the parabolic scale `σ^5`, `σ^10 = t - t₀`
  set σ₀ := min (ρ / 6) (min (1 / 2) (t₂ - t₀)) with hσ₀def
  have hσ₀ : 0 < σ₀ := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have hσ₀ρ : σ₀ ≤ ρ / 6 := min_le_left _ _
  have hσ₀1 : σ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₀t : σ₀ ≤ t₂ - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hjet : ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ k ≤ 20, ∀ y ∈ closedBall y₀ ρ,
      ‖iteratedFDeriv ℝ k (w (t₀ + σ ^ 10)) y‖ ≤
        rescaledJetConstant N ell K k * Mw * 2 ^ k / σ ^ (5 * k) := by
    intro σ hσ hσσ₀ k hk y hy
    have hσ1 : σ ≤ 1 := (hσσ₀.trans hσ₀1).trans (by norm_num)
    have hσ5 : σ ^ 5 ≤ σ := pow_le_of_le_one hσ.le hσ1 (by norm_num)
    have hσ10 : σ ^ 10 ≤ σ := pow_le_of_le_one hσ.le hσ1 (by norm_num)
    set r := σ ^ 5 / 2 with hrdef
    have hr : 0 < r := by positivity
    have hr1 : r ≤ 1 := by rw [hrdef]; linarith
    have hrρ : r ≤ ρ := by rw [hrdef]; linarith
    have ht1 : t₀ + σ ^ 10 < t₁ := by linarith
    have hr2 : r ^ 2 = σ ^ 10 / 4 := by rw [hrdef]; ring
    have htr : t₀ < t₀ + σ ^ 10 - r ^ 2 := by rw [hr2]; nlinarith [pow_pos hσ 10]
    have hIr : Icc (t₀ + σ ^ 10 - r ^ 2) (t₀ + σ ^ 10) ⊆ Icc t₀ t₁ :=
      Icc_subset_Icc htr.le ht1.le
    have hsub := hball y hy r hrρ
    have hbr : ball y r ⊆ closedBall y₀ R := ball_subset_closedBall.trans hsub
    have h := norm_iteratedFDeriv_le_of_rescaled_jets k hell hK hMw0 hr hr1 ht1 htr hU
      (hsub.trans hRU) A drift w (fun s hs => hAsm s (hIr hs)) (fun s hs => hdsm s (hIr hs))
      (fun s hs z hz => hsymm s (hIr hs) z (hbr hz))
      (fun s hs z hz => hellip s (hIr hs) z (hbr hz))
      (fun s hs z hz j hj => hAK s (hIr hs) z (hbr hz) j (hj.trans hk))
      (fun s hs z hz j hj => hdK s (hIr hs) z (hbr hz) j (hj.trans hk))
      hws hPDE (fun s hs z hz => hMw s (hIr hs) z (hsub hz))
    refine h.trans (le_of_eq ?_)
    rw [hrdef, div_pow, ← pow_mul]
    field_simp
  -- the interpolation cascade for `v`
  have hJ : ∀ k, 0 ≤ rescaledJetConstant N ell K k := fun k => Real.sqrt_nonneg _
  set Q := (rescaledJetConstant N ell K 18 + rescaledJetConstant N ell K 19 +
    rescaledJetConstant N ell K 20) * Mw * 2 ^ 20 + P with hQdef
  have hQ : 0 ≤ Q := by
    have := hJ 18
    have := hJ 19
    have := hJ 20
    positivity
  set E₁ := cascadeConstant₁ N C₂ Q with hE₁def
  set E₂ := cascadeConstant₂ N C₂ Q with hE₂def
  set E₃ := cascadeConstant₃ N C₂ Q with hE₃def
  have hcas : ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ y ∈ closedBall y₀ (ρ / 2),
      ‖iteratedFDeriv ℝ 1 (v (t₀ + σ ^ 10)) y‖ ≤ E₁ * σ ^ 12 ∧
      ‖iteratedFDeriv ℝ 2 (v (t₀ + σ ^ 10)) y‖ ≤ E₂ * σ ^ 6 ∧
      ‖iteratedFDeriv ℝ 3 (v (t₀ + σ ^ 10)) y‖ ≤ E₃ := by
    intro σ hσ hσσ₀ y hy
    have hσ1 : σ ≤ 1 := (hσσ₀.trans hσ₀1).trans (by norm_num)
    have hσ10 : σ ^ 10 ≤ σ := pow_le_of_le_one hσ.le hσ1 (by norm_num)
    have hσ6 : σ ^ 6 ≤ σ := pow_le_of_le_one hσ.le hσ1 (by norm_num)
    have htI : t₀ + σ ^ 10 ∈ Ioo t₀ t₁ := ⟨by linarith [pow_pos hσ 10], by linarith⟩
    have ht2 : t₀ + σ ^ 10 ∈ Icc t₀ t₂ := ⟨by linarith [pow_pos hσ 10], by linarith⟩
    have hF : ContDiffOn ℝ ∞ (v (t₀ + σ ^ 10)) U :=
      (hwslice _ htI).sub (hΦslice _)
    have hρU : closedBall y₀ ρ ⊆ U :=
      (closedBall_subset_closedBall (by linarith)).trans hRU
    have h0 : ∀ y ∈ closedBall y₀ ρ, |v (t₀ + σ ^ 10) y| ≤ C₂ * σ ^ 20 := by
      intro y hy
      have h := hbar y hy _ ht2
      rwa [add_sub_cancel_left, ← pow_mul] at h
    have hhigh : ∀ k ≤ 2, ∀ y ∈ closedBall y₀ ρ,
        ‖iteratedFDeriv ℝ (k + 18) (v (t₀ + σ ^ 10)) y‖ ≤ Q / σ ^ (5 * (k + 18)) := by
      intro k hk y hy
      have hyU := hρU hy
      have hyR : y ∈ closedBall y₀ R := (closedBall_subset_closedBall (by linarith)) hy
      have hm : k + 18 ≤ 20 := by omega
      have hk' : ((k + 18 : ℕ) : WithTop ℕ∞) ≤ ∞ := natCast_le_infty (k + 18)
      have hsub : iteratedFDeriv ℝ (k + 18) (v (t₀ + σ ^ 10)) y =
          iteratedFDeriv ℝ (k + 18) (w (t₀ + σ ^ 10)) y -
            iteratedFDeriv ℝ (k + 18) (Φ (t₀ + σ ^ 10)) y :=
        iteratedFDeriv_sub_apply (((hwslice _ htI).contDiffAt (hU.mem_nhds hyU)).of_le hk')
          (((hΦslice _).contDiffAt (hU.mem_nhds hyU)).of_le hk')
      have hpow : 0 < σ ^ (5 * (k + 18)) := pow_pos hσ _
      have hpow1 : σ ^ (5 * (k + 18)) ≤ 1 := pow_le_one₀ hσ.le hσ1
      have hJk : rescaledJetConstant N ell K (k + 18) * Mw * 2 ^ (k + 18) ≤
          (rescaledJetConstant N ell K 18 + rescaledJetConstant N ell K 19 +
            rescaledJetConstant N ell K 20) * Mw * 2 ^ 20 := by
        have h2 : (2 : ℝ) ^ (k + 18) ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hm
        have hJs : rescaledJetConstant N ell K (k + 18) ≤ rescaledJetConstant N ell K 18 +
            rescaledJetConstant N ell K 19 + rescaledJetConstant N ell K 20 := by
          interval_cases k <;> simp only [Nat.reduceAdd] <;> linarith [hJ 18, hJ 19, hJ 20]
        have := hJ (k + 18)
        calc rescaledJetConstant N ell K (k + 18) * Mw * 2 ^ (k + 18)
            ≤ rescaledJetConstant N ell K (k + 18) * Mw * 2 ^ 20 := by gcongr
          _ ≤ _ := by gcongr
      rw [hsub]
      calc ‖iteratedFDeriv ℝ (k + 18) (w (t₀ + σ ^ 10)) y -
            iteratedFDeriv ℝ (k + 18) (Φ (t₀ + σ ^ 10)) y‖
          ≤ ‖iteratedFDeriv ℝ (k + 18) (w (t₀ + σ ^ 10)) y‖ +
            ‖iteratedFDeriv ℝ (k + 18) (Φ (t₀ + σ ^ 10)) y‖ := norm_sub_le _ _
        _ ≤ rescaledJetConstant N ell K (k + 18) * Mw * 2 ^ (k + 18) / σ ^ (5 * (k + 18)) +
            P := add_le_add (hjet σ hσ hσσ₀ (k + 18) hm y hy)
              (hP _ (Ioo_subset_Icc_self htI) (k + 18) hm y hyR)
        _ ≤ Q / σ ^ (5 * (k + 18)) := by
            rw [hQdef, add_div]
            refine add_le_add (div_le_div_of_nonneg_right hJk hpow.le) ?_
            rw [le_div_iff₀ hpow]
            exact mul_le_of_le_one_right hP0 hpow1
    have hyρ : y ∈ closedBall y₀ (ρ - 3 * σ ^ 6) :=
      closedBall_subset_closedBall (by linarith) hy
    exact norm_iteratedFDeriv_le_of_cascade hU hF hσ hσ1 hC₂ hQ hρU h0 hhigh y hyρ
  -- the derivative bounds of `v` at every time near `t₀`
  set δ := σ₀ ^ 10 with hδdef
  have hδ : 0 < δ := pow_pos hσ₀ 10
  have hδσ : δ ≤ σ₀ := pow_le_of_le_one hσ₀.le (hσ₀1.trans (by norm_num)) (by norm_num)
  have hvb : ∀ t ∈ Ioo t₀ (t₀ + δ), ∀ y ∈ closedBall y₀ (ρ / 2),
      ‖iteratedFDeriv ℝ 1 (v t) y‖ ≤ E₁ * (t - t₀) ∧ ‖iteratedFDeriv ℝ 2 (v t) y‖ ≤ E₂ ∧
      ‖iteratedFDeriv ℝ 3 (v t) y‖ ≤ E₃ := by
    intro t ht y hy
    have hτ : 0 < t - t₀ := sub_pos.mpr ht.1
    set σ := (t - t₀) ^ ((1 : ℝ) / 10) with hσdef
    have hσ : 0 < σ := Real.rpow_pos_of_pos hτ _
    have hσ10 : σ ^ 10 = t - t₀ := by
      rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
      norm_num
    have hσσ₀ : σ ≤ σ₀ := by
      by_contra hcon
      push Not at hcon
      have := pow_lt_pow_left₀ hcon hσ₀.le (by norm_num : (10 : ℕ) ≠ 0)
      linarith [ht.2]
    have hσ1 : σ ≤ 1 := (hσσ₀.trans hσ₀1).trans (by norm_num)
    have ht' : t = t₀ + σ ^ 10 := by linarith
    obtain ⟨b1, b2, b3⟩ := hcas σ hσ hσσ₀ y hy
    rw [← ht'] at b1 b2 b3
    have hE₁0 : 0 ≤ E₁ := cascadeConstant₁_nonneg N hC₂ hQ
    have hE₂0 : 0 ≤ E₂ := cascadeConstant₂_nonneg N hC₂ hQ
    refine ⟨b1.trans ?_, b2.trans ?_, b3⟩
    · rw [← hσ10]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1 (by norm_num)) hE₁0
    · exact mul_le_of_le_one_right hE₂0 (pow_le_one₀ hσ.le hσ1)
  -- assembly
  have hE₁0 : 0 ≤ E₁ := cascadeConstant₁_nonneg N hC₂ hQ
  have hE₂0 : 0 ≤ E₂ := cascadeConstant₂_nonneg N hC₂ hQ
  have hE₃0 : 0 ≤ E₃ := cascadeConstant₃_nonneg N hC₂ hQ
  have hδ1 : δ ≤ 1 := hδσ.trans (hσ₀1.trans (by norm_num))
  have hδt : t₀ + δ < t₁ := by linarith
  set ε := ρ / 2 with hεdef
  have hε : 0 < ε := half_pos hρ
  have hεR : ε ≤ R := by linarith
  have hεU : ∀ y ∈ ball y₀ ε, y ∈ closedBall y₀ (ρ / 2) := fun y hy => ball_subset_closedBall hy
  have hεR' : ∀ y ∈ ball y₀ ε, y ∈ closedBall y₀ R := fun y hy =>
    closedBall_subset_closedBall (by linarith) (hεU y hy)
  have hIco : ∀ s ∈ Ico t₀ (t₀ + δ), s = t₀ ∨ s ∈ Ioo t₀ t₁ := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hs.2.trans hδt⟩
  have hwsl : ∀ s ∈ Ico t₀ (t₀ + δ), ContDiffOn ℝ ∞ (w s) U := by
    intro s hs
    rcases hIco s hs with h | h
    · rw [h]
      exact hw0
    · exact hwslice s h
  have hwΦv : ∀ s, w s = Φ s + v s := fun s => by
    funext y
    simp only [hvdef, Pi.add_apply]
    ring
  have hfd : ∀ s ∈ Ico t₀ (t₀ + δ), ∀ y ∈ U,
      fderiv ℝ (w s) y = fderiv ℝ (Φ s) y + fderiv ℝ (v s) y := by
    intro s hs y hy
    have h1 : DifferentiableAt ℝ (Φ s) y :=
      ((hΦslice s).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (v s) y :=
      (((hwsl s hs).sub (hΦslice s)).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [hwΦv s]
    exact fderiv_add h1 h2
  have hv0' : v t₀ = fun _ => 0 := funext hv0
  have hnormfd : ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)),
      ‖fderiv ℝ f y‖ = ‖iteratedFDeriv ℝ 1 f y‖ := fun f y => by
    rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
  have hDvb : ∀ s ∈ Ico t₀ (t₀ + δ), ∀ y ∈ ball y₀ ε, ‖fderiv ℝ (v s) y‖ ≤ E₁ * (s - t₀) := by
    intro s hs y hy
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hv0', fderiv_const_apply, norm_zero, sub_self, mul_zero]
    · rw [hnormfd]
      exact (hvb s ⟨h, hs.2⟩ y (hεU y hy)).1
  refine ⟨δ, hδ, ε, hε, ((Fintype.card (Fin N) : ℝ) ^ 2 + 2) * 2 ^ 1 * K *
    (Mw + P + E₁ + E₂ + E₃), fun s y => fderiv ℝ (w s) y, hεR, hδt, ?_, ?_, ?_⟩
  · -- (C1): joint continuity of the spatial differential
    have hDΦc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) => fderiv ℝ (Φ q.1) q.2)
        (univ ×ˢ U) := continuousOn_fderiv_slice (isOpen_univ.prod hU) hΦs
    have hDwc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) => fderiv ℝ (w q.1) q.2)
        (Ioo t₀ t₁ ×ˢ U) := continuousOn_fderiv_slice (isOpen_Ioo.prod hU) hws
    have hDvc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) => fderiv ℝ (v q.1) q.2)
        (Ico t₀ (t₀ + δ) ×ˢ ball y₀ ε) := by
      intro q hq
      rcases eq_or_lt_of_le hq.1.1 with h | h
      · -- at the initial time
        have hq0 : fderiv ℝ (v q.1) q.2 = 0 := by
          rw [← h, hv0', fderiv_const_apply]
        change Tendsto _ _ (𝓝 (fderiv ℝ (v q.1) q.2))
        rw [hq0]
        refine squeeze_zero_norm' ?_ (a := fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
          E₁ * (p.1 - t₀)) ?_
        · filter_upwards [self_mem_nhdsWithin] with p hp using hDvb p.1 hp.1 p.2 hp.2
        · have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) => E₁ * (p.1 - t₀)) :=
            continuous_const.mul (continuous_fst.sub continuous_const)
          have h0 : E₁ * (q.1 - t₀) = 0 := by rw [← h, sub_self, mul_zero]
          rw [← h0]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · -- at later times the differential of `v` is that of `w` minus that of `Φ`
        have hopen : IsOpen (Ioo t₀ (t₀ + δ) ×ˢ ball y₀ ε) := isOpen_Ioo.prod isOpen_ball
        have hqo : q ∈ Ioo t₀ (t₀ + δ) ×ˢ ball y₀ ε := ⟨⟨h, hq.1.2⟩, hq.2⟩
        have hsubo : Ioo t₀ (t₀ + δ) ×ˢ ball y₀ ε ⊆ Ioo t₀ t₁ ×ˢ U := fun p hp =>
          ⟨⟨hp.1.1, hp.1.2.trans hδt⟩, hRU (hεR' p.2 hp.2)⟩
        have hcon : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
            fderiv ℝ (w p.1) p.2 - fderiv ℝ (Φ p.1) p.2) (Ioo t₀ (t₀ + δ) ×ˢ ball y₀ ε) :=
          (hDwc.mono hsubo).sub (hDΦc.mono fun p hp => ⟨mem_univ _, (hsubo hp).2⟩)
        have heq : EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) => fderiv ℝ (v p.1) p.2)
            (fun p => fderiv ℝ (w p.1) p.2 - fderiv ℝ (Φ p.1) p.2)
            (Ioo t₀ (t₀ + δ) ×ˢ ball y₀ ε) := by
          intro p hp
          simp only
          rw [hfd p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 (hsubo hp).2]
          abel
        exact ((hcon.congr heq).continuousAt (hopen.mem_nhds hqo)).continuousWithinAt
    refine ContinuousOn.congr ((hDΦc.mono fun p hp => ⟨mem_univ _, hRU (hεR' p.2 hp.2)⟩).add
      hDvc) ?_
    intro p hp
    exact hfd p.1 hp.1 p.2 (hRU (hεR' p.2 hp.2))
  · -- (C1): the spatial differential
    intro s hs y hy
    exact (((hwsl s hs).contDiffAt (hU.mem_nhds (hRU (hεR' y hy)))).differentiableAt
      (by simp)).hasFDerivAt
  · -- (C2): the time derivative is Lipschitz in space
    intro s hs y hy y' hy'
    have hsI : s ∈ Ioo t₀ t₁ := ⟨hs.1, hs.2.trans hδt⟩
    have hsIcc : s ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hsI
    set f := coordinateEvolution e (A s) (drift s) (fun _ => 0) (w s) with hfdef
    have hfeq : f = coordinateGenerator (A s) (drift s) (w s) := by
      funext z
      simp only [hfdef, coordinateEvolution, coordinateGenerator, he, zero_mul, add_zero]
    have hfs : ContDiffOn ℝ ∞ f U := by
      rw [hfeq]
      exact contDiffOn_coordinateGenerator hU (hAsm s hsIcc) (hdsm s hsIcc) (hwslice s hsI)
    set S := Mw + P + E₁ + E₂ + E₃ with hSdef
    have hS0 : 0 ≤ S := by positivity
    have hwS : ∀ z ∈ ball y₀ ε, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (w s) z‖ ≤ S := by
      intro z hz j hj
      have hzU := hRU (hεR' z hz)
      by_cases hj0 : j = 0
      · subst hj0
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have := hMw s hsIcc z (hεR' z hz)
        linarith
      · have hjk : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := natCast_le_infty j
        have hsplit : iteratedFDeriv ℝ j (w s) z =
            iteratedFDeriv ℝ j (Φ s) z + iteratedFDeriv ℝ j (v s) z := by
          rw [hwΦv s]
          exact iteratedFDeriv_add_apply
            (((hΦslice s).contDiffAt (hU.mem_nhds hzU)).of_le hjk)
            ((((hwslice s hsI).sub (hΦslice s)).contDiffAt (hU.mem_nhds hzU)).of_le hjk)
        have hPj := hP s hsIcc j (by omega) z (hεR' z hz)
        obtain ⟨b1, b2, b3⟩ := hvb s hs z (hεU z hz)
        have hτ1 : E₁ * (s - t₀) ≤ E₁ :=
          mul_le_of_le_one_right hE₁0 (by linarith [hs.2])
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        interval_cases j <;> first | exact absurd rfl hj0 | linarith
    have hLip : ∀ z ∈ ball y₀ ε, ‖fderiv ℝ f z‖ ≤
        ((Fintype.card (Fin N) : ℝ) ^ 2 + 2) * 2 ^ 1 * K * S := by
      intro z hz
      have hzR := hεR' z hz
      rw [hnormfd]
      exact norm_iteratedFDeriv_coordinateEvolution_le hU e (A s) (drift s) (fun _ => 0) (w s)
        (hAsm s hsIcc) (hdsm s hsIcc) contDiffOn_const (hwslice s hsI) (hRU hzR) 1 hK hS0
        (fun j hj i l => hAK s hsIcc z hzR j (by omega) i l)
        (fun j hj => hdK s hsIcc z hzR j (by omega))
        (fun j _ => by simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, hK])
        (hwS z hz)
    have hdiff : ∀ z ∈ ball y₀ ε, DifferentiableAt ℝ f z := fun z hz =>
      (hfs.contDiffAt (hU.mem_nhds (hRU (hεR' z hz)))).differentiableAt (by simp)
    have hmv := (convex_ball y₀ ε).norm_image_sub_le_of_norm_fderiv_le hdiff hLip hy' hy
    rw [(hPDE s hsI y (hRU (hεR' y hy))).deriv, (hPDE s hsI y' (hRU (hεR' y' hy'))).deriv,
      ← hfeq, ← Real.norm_eq_abs]
    exact hmv

end RicciFlow.Analysis.Heat.InitialRegularityLocal
