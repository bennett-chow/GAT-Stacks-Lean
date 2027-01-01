/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SpatialJetBounds

/-!
# Interior jet bounds at a small parabolic scale

The interior jet bounds `coordinate_spatial_jet_bound` of the local-cylinder library are stated
on cylinders of radius at most one, with constants depending on the radii. Rescaling a solution
of `∂_t u = Σ A^{ij} ∂_i ∂_j u + drift · ∇u` on the parabolic cylinder `[t - r², t] × B̄(y, r)`,
`r ≤ 1`, to the unit cylinder, the rescaled coefficients `A(t + r² s, y + r x)` and
`r drift(t + r² s, y + r x)` satisfy the same ellipticity and the same derivative bounds. This
gives the scale-invariant estimate `‖D^k u(t, y)‖ ≤ C_k M r^{-k}`, `M = sup |u|`.

## Main results

- `iteratedFDeriv_comp_affine`: `D^k (f(y + r ·))(x) = r^k D^k f(y + r x)`.
- `norm_iteratedFDeriv_le_of_rescaled_jets`: the scale-invariant interior jet bound.
-/

open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat.InitialRegularityLocal

open RicciFlow.Analysis.Parabolic.LocalCylinder

section Affine

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Iterated derivatives of an affine rescaling.** `D^k (f(y + r ·))(x) = r^k D^k f(y + r x)`
for `r ≠ 0` (no regularity of `f` is needed). -/
theorem iteratedFDeriv_comp_affine (f : V → F) (y : V) {r : ℝ} (hr : r ≠ 0) (k : ℕ) (x : V) :
    iteratedFDeriv ℝ k (fun z => f (y + r • z)) x = r ^ k • iteratedFDeriv ℝ k f (y + r • x) := by
  set g : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) with hg
  have hgx : ∀ z, g z = r • z := fun z => by
    rw [hg, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0]
  have hcomp : (fun z => f (y + r • z)) = (fun w => f (y + w)) ∘ g := by
    funext z
    simp only [Function.comp_apply, hgx]
  have h := g.iteratedFDerivWithin_comp_right (fun w => f (y + w)) uniqueDiffOn_univ
    (mem_univ (g x)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [hcomp, h, iteratedFDeriv_comp_add_left, hgx]
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    hgx, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_apply]

/-- The norm of the iterated derivative of an affine rescaling. -/
theorem norm_iteratedFDeriv_comp_affine (f : V → F) (y : V) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (x : V) :
    ‖iteratedFDeriv ℝ k (fun z => f (y + r • z)) x‖ =
      r ^ k * ‖iteratedFDeriv ℝ k f (y + r • x)‖ := by
  rw [iteratedFDeriv_comp_affine f y hr.ne' k x, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_of_pos hr]

end Affine

/-- The numerical constant of the scale-invariant interior jet bound of order `k`. -/
def rescaledJetConstant (N : ℕ) (ell K : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((N : ℝ) ^ k * jetInteriorSumCoefficient N ell K k 1 (1 / 2))

variable {N : ℕ}

/-- **Scale-invariant interior jet bound.** Let `u` be smooth on `(t₀, t₁) × U` and solve
`∂_t u = Σ A^{ij} ∂_i ∂_j u + drift · ∇u` there. If `[t - r², t] ⊆ (t₀, t₁)`, `r ≤ 1`,
`B̄(y, r) ⊆ U`, the coefficients are elliptic with constant `ell` on `B(y, r)`, their spatial
derivatives up to order `k` are bounded by `K` there, and `|u| ≤ M` on
`[t - r², t] × B̄(y, r)`, then `‖D^k u(t, y)‖ ≤ rescaledJetConstant N ell K k * M / r ^ k`. -/
theorem norm_iteratedFDeriv_le_of_rescaled_jets {t₀ t₁ ell K M r t : ℝ} (k : ℕ)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : t < t₁) (htr : t₀ < t - r ^ 2)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) {y : EuclideanSpace ℝ (Fin N)}
    (hyU : closedBall y r ⊆ U)
    (A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hAsm : ∀ s ∈ Icc (t - r ^ 2) t, ∀ i j, ContDiffOn ℝ ∞ (fun z => A s z i j) U)
    (hdsm : ∀ s ∈ Icc (t - r ^ 2) t, ContDiffOn ℝ ∞ (drift s) U)
    (hsymm : ∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ ball y r, (A s z).IsHermitian)
    (hellip : ∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ ball y r, ∀ ξ : Fin N → ℝ,
      ell * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A s z i j * ξ i * ξ j)
    (hAK : ∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ ball y r, ∀ j ≤ k, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun z => A s z i l) z‖ ≤ K)
    (hdK : ∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ ball y r, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (drift s) z‖ ≤ K)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioo t₀ t₁ ×ˢ U))
    (hPDE : ∀ s ∈ Ioo t₀ t₁, ∀ z ∈ U, HasDerivAt (fun s' => u s' z)
      (∑ i, ∑ j, A s z i j * fderiv ℝ (fderiv ℝ (u s)) z (EuclideanSpace.basisFun (Fin N) ℝ i)
        (EuclideanSpace.basisFun (Fin N) ℝ j) + fderiv ℝ (u s) z (drift s z)) s)
    (hbound : ∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ closedBall y r, |u s z| ≤ M) :
    ‖iteratedFDeriv ℝ k (u t) y‖ ≤ rescaledJetConstant N ell K k * M / r ^ k := by
  set e := EuclideanSpace.basisFun (Fin N) ℝ with he
  set φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x => y + r • x with hφ
  set U' := φ ⁻¹' U with hU'def
  set T : ℝ → ℝ := fun s => t + r ^ 2 * s with hT
  set ũ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x => u (T s) (φ x) with hũ
  set Ã : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun s x => A (T s) (φ x) with hÃ
  set dR : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun s x => r • drift (T s) (φ x) with hdR
  have hφc : ContDiff ℝ ∞ φ := by
    simp only [hφ]
    fun_prop
  have hφdist : ∀ x, dist (φ x) y = r * ‖x‖ := fun x => by
    rw [hφ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hφcb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, φ x ∈ closedBall y r := by
    intro x hx
    rw [mem_closedBall, hφdist]
    rw [mem_closedBall, dist_zero_right] at hx
    nlinarith
  have hφb : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ x ∈ ball y r := by
    intro x hx
    rw [mem_ball, hφdist]
    rw [mem_ball, dist_zero_right] at hx
    nlinarith
  have hφU : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ x ∈ U :=
    fun x hx => hyU (ball_subset_closedBall (hφb x hx))
  have hTs : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, T s ∈ Icc (t - r ^ 2) t := by
    intro s hs
    simp only [hT]
    constructor <;> nlinarith [hs.1, hs.2, sq_nonneg r]
  have hTs' : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, T s ∈ Ioo t₀ t₁ := by
    intro s hs
    have h := hTs s hs
    exact ⟨htr.trans_le h.1, h.2.trans_lt ht⟩
  have hU' : IsOpen U' := hU.preimage hφc.continuous
  have hball' : closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ U' := fun x hx => hyU (hφcb x hx)
  have hab : (0 : ℝ) - 1 ^ 2 < 0 := by norm_num
  -- smoothness of the rescaled solution
  have hũs : ContDiffOn ℝ ∞ (Function.uncurry ũ) (Icc (0 - (1 : ℝ) ^ 2) 0 ×ˢ U') := by
    have hΦ : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) => (T p.1, φ p.2)) :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hφc.comp contDiff_snd)
    exact hu.comp hΦ.contDiffOn (fun p hp => ⟨hTs' p.1 hp.1, hp.2⟩)
  have hÃs : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ∀ i j,
      ContDiffOn ℝ ∞ (fun x => Ã s x i j) (ball 0 1) :=
    fun s hs i j => (hAsm (T s) (hTs s hs) i j).comp hφc.contDiffOn (fun x hx => hφU x hx)
  have hdRs0 : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0,
      ContDiffOn ℝ ∞ (fun x => drift (T s) (φ x)) U' :=
    fun s hs => (hdsm (T s) (hTs s hs)).comp hφc.contDiffOn (fun x hx => hx)
  have hdRs : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ContDiffOn ℝ ∞ (dR s) (ball 0 1) :=
    fun s hs => ((hdRs0 s hs).const_smul r).mono (ball_subset_closedBall.trans hball')
  have hÃK : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ j ≤ k, ∀ i l, ‖iteratedFDeriv ℝ j (fun x => Ã s x i l) x‖ ≤ K := by
    intro s hs x hx j hj i l
    have h := norm_iteratedFDeriv_comp_affine (fun z => A (T s) z i l) y hr j x
    change ‖iteratedFDeriv ℝ j (fun z => A (T s) (y + r • z) i l) x‖ ≤ K
    rw [h]
    have hb := hAK (T s) (hTs s hs) (φ x) (hφb x hx) j hj i l
    have hrj : r ^ j ≤ 1 := pow_le_one₀ hr.le hr1
    calc r ^ j * ‖iteratedFDeriv ℝ j (fun z => A (T s) z i l) (y + r • x)‖ ≤ 1 * K :=
          mul_le_mul hrj hb (norm_nonneg _) zero_le_one
      _ = K := one_mul K
  have hdRK : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (dR s) x‖ ≤ K := by
    intro s hs x hx j hj
    have hcd : ContDiffAt ℝ j (fun x => drift (T s) (φ x)) x :=
      ((hdRs0 s hs).contDiffAt (hU'.mem_nhds (hball' (ball_subset_closedBall hx)))).of_le
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    have hsm : dR s = r • fun x => drift (T s) (φ x) := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h := norm_iteratedFDeriv_comp_affine (drift (T s)) y hr j x
    change r * ‖iteratedFDeriv ℝ j (fun z => drift (T s) (y + r • z)) x‖ ≤ K
    rw [h]
    have hb := hdK (T s) (hTs s hs) (φ x) (hφb x hx) j hj
    have hrj : r * r ^ j ≤ 1 := by
      rw [← pow_succ']
      exact pow_le_one₀ hr.le hr1
    calc r * (r ^ j * ‖iteratedFDeriv ℝ j (drift (T s)) (y + r • x)‖) =
          (r * r ^ j) * ‖iteratedFDeriv ℝ j (drift (T s)) (y + r • x)‖ := by ring
      _ ≤ 1 * K := mul_le_mul hrj hb (norm_nonneg _) zero_le_one
      _ = K := one_mul K
  have hcK : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j ((fun _ _ => (0 : ℝ)) s) x‖ ≤ K := by
    intro s _ x _ j _
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, hK]
  have hPDE' : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      cylinderOperator (0 - 1 ^ 2) 0 e Ã dR ũ s x = (fun _ _ => (0 : ℝ)) s x * ũ s x := by
    intro s hs x hx
    have hxU := hφU x hx
    have hTd : HasDerivAt T (r ^ 2) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (r ^ 2)).const_add t
    have htime := (hPDE (T s) (hTs' s hs) (φ x) hxU).comp s hTd
    have hdw : derivWithin (fun s' => ũ s' x) (Icc (0 - 1 ^ 2) 0) s =
        (∑ i, ∑ j, A (T s) (φ x) i j * fderiv ℝ (fderiv ℝ (u (T s))) (φ x) (e i) (e j) +
          fderiv ℝ (u (T s)) (φ x) (drift (T s) (φ x))) * r ^ 2 :=
      htime.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab) s hs)
    have hsec : ∀ i j, fderiv ℝ (fderiv ℝ (ũ s)) x (e i) (e j) =
        r ^ 2 * fderiv ℝ (fderiv ℝ (u (T s))) (φ x) (e i) (e j) := by
      intro i j
      have h2 := iteratedFDeriv_comp_affine (u (T s)) y hr.ne' 2 x
      have hl := congrArg (fun T' => T' ![e i, e j]) h2
      simp only [iteratedFDeriv_two_apply, smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hl
      exact hl
    have hfirst : ∀ v, fderiv ℝ (ũ s) x v = r * fderiv ℝ (u (T s)) (φ x) v := by
      intro v
      have h1 := iteratedFDeriv_comp_affine (u (T s)) y hr.ne' 1 x
      have hl := congrArg (fun T' => T' ![v]) h1
      simp only [iteratedFDeriv_one_apply, smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        pow_one] at hl
      exact hl
    unfold cylinderOperator
    rw [hdw, hfirst]
    simp only [hsec, hdR, map_smul, smul_eq_mul, zero_mul]
    have hsum : ∑ i, ∑ j, Ã s x i j * (r ^ 2 * fderiv ℝ (fderiv ℝ (u (T s))) (φ x) (e i) (e j)) =
        r ^ 2 * ∑ i, ∑ j, A (T s) (φ x) i j * fderiv ℝ (fderiv ℝ (u (T s))) (φ x) (e i) (e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hÃ]
      ring
    rw [hsum]
    ring
  have hbound' : ∀ s ∈ Icc (0 - (1 : ℝ) ^ 2) 0, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      |ũ s x| ≤ M := fun s hs x hx => hbound (T s) (hTs s hs) (φ x) (hφcb x hx)
  have key := coordinate_spatial_jet_bound (b := 0) (R := 1) (r := 1 / 2) (by norm_num)
    (by norm_num) le_rfl hell hK hM 0 hU' hball' e Ã dR (fun _ _ => 0) ũ k hũs hÃs hdRs
    (fun _ _ => contDiffOn_const)
    (fun s hs x hx => hsymm (T s) (hTs s hs) (φ x) (hφb x hx))
    (fun s hs x hx ξ => hellip (T s) (hTs s hs) (φ x) (hφb x hx) ξ)
    hÃK hdRK hcK hPDE' hbound' 0 ⟨by norm_num, le_rfl⟩ 0 (mem_closedBall_self (by norm_num))
  have hT0 : T 0 = t := by simp [hT]
  have hscale : ‖iteratedFDeriv ℝ k (ũ 0) 0‖ = r ^ k * ‖iteratedFDeriv ℝ k (u t) y‖ := by
    have h := norm_iteratedFDeriv_comp_affine (u t) y hr k 0
    rw [smul_zero, add_zero] at h
    rw [← h]
    simp only [hũ, hT0, hφ]
  rw [hscale, Fintype.card_fin] at key
  rw [le_div_iff₀ (pow_pos hr k), mul_comm]
  exact key

end RicciFlow.Analysis.Heat.InitialRegularityLocal
