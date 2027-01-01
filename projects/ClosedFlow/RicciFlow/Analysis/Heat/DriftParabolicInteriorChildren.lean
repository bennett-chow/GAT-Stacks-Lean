/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyJetBoundChildren
import RicciFlow.Analysis.Heat.EuclideanParabolicInterior
import RicciFlow.Analysis.Calculus.ProductSliceDerivatives

/-! # Interior jet bounds for drift parabolic equations from a `C⁰` bound

We prove the generic statement `DriftParabolicJetFromSupStatement d` (frozen in
`RicciFlow.Bamler.Structure.CentredChartFamilyJetBoundChildren`): solutions of
`∂_s f = A^{kl} ∂_k ∂_l f + b^k ∂_k f` on `U ⊆ ℝ^d × ℝ` (time last), with coefficients eventually
bounded in every `C^r` and eventually uniformly elliptic on compacta, and a locally uniform `C⁰`
bound, have locally uniformly bounded jets of every order.

The analytic content is the proved interior estimate
`RicciFlow.Analysis.Parabolic.LocalCylinder.exists_eventual_inner_mixed_jet_bound`, whose
operator `cylinderOperator` already carries a first-order drift term: the zeroth-order
restriction of `euclideanParabolicInterior` lives only in its Riemannian wrapper
(`ε Δ_G + c`), not in the cylinder estimate. What remains is bookkeeping, over two named
children, both proved here:

* `DriftSwapUniformSmoothStatement d`: coefficient families with eventual `C^r` bounds on
  compacta of `U`, read in the time-first coordinates `(s, y) ↦ (y, s)`, are eventually
  uniformly smooth on an open set with compact closure in the swapped `U`;
* `DriftSliceOperatorStatement d`: the time-first slice of a smooth function, with the
  symmetrized leading coefficients, has `cylinderOperator` equal to
  `∂_s g - A^{kl} ∂_k ∂_l g - b^k ∂_k g` of the time-last function.

The assembly (`driftParabolicJetFromSup_of_children`) symmetrizes `A`, feeds the cylinder
estimate on small cylinders with zero potential, recovers full jets from mixed jets
(`exists_full_jet_bound_of_mixed_le`), swaps back by a linear isometry and covers compacta.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open RicciFlow.Bamler.Structure RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped ContDiff Topology NNReal
namespace RicciFlow.Analysis.Heat.DriftParabolic

/-- Symmetrizing the coefficients does not change a contraction against a symmetric array. -/
theorem sum_half_symm_mul {d : ℕ} (P H : Fin d → Fin d → ℝ) (hH : ∀ k l, H k l = H l k) :
    ∑ k, ∑ l, (P k l + P l k) / 2 * H k l = ∑ k, ∑ l, P k l * H k l := by
  have h2 : ∑ k, ∑ l, P l k * H k l = ∑ k, ∑ l, P k l * H k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hH]
  calc ∑ k, ∑ l, (P k l + P l k) / 2 * H k l
      = (∑ k, ∑ l, P k l * H k l + ∑ k, ∑ l, P l k * H k l) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, P k l * H k l := by rw [h2]; ring

/-! ## Child 1: coefficients in time-first coordinates -/

/-- **Child 1 (coefficient transfer).** Let `W i` be open sets exhausting the compacta of
`U ⊆ ℝ^d × ℝ`, `F i` smooth on `W i`, and every `C^r` norm of `F i` eventually bounded on each
compact subset of `U`. If `O ⊆ Q` with `O` open, `Q` compact and `(s, y) ∈ Q ⇒ (y, s) ∈ U`, then
`(s, y) ↦ F i (y, s)` is eventually uniformly smooth on `O`.

Source: elementary (the swap is a linear isometry, so jets transform by
`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`; compact sets go to compact sets).
Route: eventually the compact `swap '' Q ⊆ W i`, so the composite is smooth on `O`; a compact
`Q' ⊆ O` maps to the compact `swap '' Q' ⊆ U`, where the bounds hold. Size: about 25 lines.
Refute note: not vacuous (`F = 0`); the hypotheses are exactly the `smooth_A`, `exhausts` and
`bound` fields of `DriftParabolicFamily`, read for one coefficient. -/
def DriftSwapUniformSmoothStatement (d : ℕ) : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (W : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (F : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (O Q : Set (ℝ × EuclideanSpace ℝ (Fin d))),
    IsOpen O → IsCompact Q → O ⊆ Q → (∀ p ∈ Q, (p.2, p.1) ∈ U) →
    (∀ i, IsOpen (W i)) → (∀ K, IsCompact K → K ⊆ U → ∀ᶠ i in atTop, K ⊆ W i) →
    (∀ i, ContDiffOn ℝ ∞ (F i) (W i)) →
    (∀ K, IsCompact K → K ⊆ U → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (F i) x‖ ≤ C) →
    EventuallyUniformlySmoothOn O (fun i p => F i (p.2, p.1))

theorem driftSwapUniformSmooth (d : ℕ) : DriftSwapUniformSmoothStatement d := by
  intro U W F O Q hO hQ hOQ hQU _ hex hF hbd
  let sw := LinearIsometryEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hswc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  refine ⟨?_, fun Q' hQ' hQ'O m => ?_⟩
  · filter_upwards [hex _ (hQ.image hswc) (by rintro _ ⟨p, hp, rfl⟩; exact hQU p hp)]
      with i hi
    exact (hF i).comp sw.contDiff.contDiffOn fun p hp => hi ⟨p, hOQ hp, rfl⟩
  · obtain ⟨C, hC⟩ := hbd _ (hQ'.image hswc)
      (by rintro _ ⟨p, hp, rfl⟩; exact hQU p (hOQ (hQ'O hp))) m
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi p hp
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) => F i (p.2, p.1)) = F i ∘ sw from rfl,
      sw.norm_iteratedFDeriv_comp_right]
    exact hi _ ⟨p, hp, rfl⟩

/-! ## Child 2: the operator on time-first slices -/

/-- **Child 2 (slice operator identity).** Let `g` be smooth on an open `O ⊆ ℝ^d × ℝ`
(time last), `(x, t) ∈ O`, `t ∈ [a, b]`, `a < b`. If `A t x = (P + Pᵀ) / 2`, then
`cylinderOperator a b e A (Σ_k B^k e_k) (fun s y => g (y, s)) t x` equals
`∂_s g - Σ P^{kl} ∂_k ∂_l g - Σ B^k ∂_k g` at `(x, t)`, all derivatives full ones of `g`.

Source: elementary calculus (chain rule on slices, Schwarz symmetry of second derivatives,
`ContDiffAt.isSymmSndFDerivAt`). Route: the one-sided time derivative within `[a, b]` is the
two-sided one; the slice Hessian and gradient are the joint ones on `(v, 0)`
(`hessian_left_slice_apply`, `fderiv_left_slice_eq_comp_inl`); the symmetric part of `P`
contracts the symmetric Hessian as `P` does (`sum_half_symm_mul`). Size: about 40 lines.
Refute note: the symmetrization is needed only because `cylinderOperator`'s estimate asks for a
Hermitian matrix; for a nonsymmetric `P` the identity still holds, by Schwarz symmetry. -/
def DriftSliceOperatorStatement (d : ℕ) : Prop :=
  ∀ (a b t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (O : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (P : Fin d → Fin d → ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
    a < b → t ∈ Icc a b → IsOpen O → (x, t) ∈ O → ContDiffOn ℝ ∞ g O →
    (∀ k l, A t x k l = (P k l + P l k) / 2) →
    cylinderOperator a b (EuclideanSpace.basisFun (Fin d) ℝ) A
      (fun s y => ∑ k, B s y k • EuclideanSpace.basisFun (Fin d) ℝ k)
      (fun s y => g (y, s)) t x =
    fderiv ℝ g (x, t) (0, 1) -
      ∑ k, ∑ l, P k l * iteratedFDeriv ℝ 2 g (x, t)
        ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] -
      ∑ k, B t x k * fderiv ℝ g (x, t) (EuclideanSpace.single k (1 : ℝ), 0)

theorem driftSliceOperator (d : ℕ) : DriftSliceOperatorStatement d := by
  intro a b t x O g P A B hab ht hO hx hg hA
  have hc2 : ContDiffAt ℝ 2 g (x, t) :=
    (hg.contDiffAt (hO.mem_nhds hx)).of_le (by simp)
  have hd : DifferentiableAt ℝ g (x, t) := hc2.differentiableAt (by norm_num)
  have htime : HasDerivAt (fun s => g (x, s)) (fderiv ℝ g (x, t) (0, 1)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hsymm : IsSymmSndFDerivAt ℝ g (x, t) := hc2.isSymmSndFDerivAt (by simp)
  have hhess : ∀ k l, fderiv ℝ (fderiv ℝ (fun y => g (y, t))) x
      (EuclideanSpace.basisFun (Fin d) ℝ k) (EuclideanSpace.basisFun (Fin d) ℝ l) =
      iteratedFDeriv ℝ 2 g (x, t)
        ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] := by
    intro k l
    rw [RicciFlow.Analysis.Calculus.hessian_left_slice_apply hc2, iteratedFDeriv_two_apply]
    simp [EuclideanSpace.basisFun_apply]
  have hHs : ∀ k l, iteratedFDeriv ℝ 2 g (x, t)
      ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] =
      iteratedFDeriv ℝ 2 g (x, t)
        ![(EuclideanSpace.single l (1 : ℝ), 0), (EuclideanSpace.single k (1 : ℝ), 0)] := by
    intro k l
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hsymm _ _
  have hdrift : fderiv ℝ (fun y => g (y, t)) x
      (∑ k, B t x k • EuclideanSpace.basisFun (Fin d) ℝ k) =
      ∑ k, B t x k * fderiv ℝ g (x, t) (EuclideanSpace.single k (1 : ℝ), 0) := by
    rw [RicciFlow.Analysis.Calculus.fderiv_left_slice_eq_comp_inl hd]
    simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]
  simp only [cylinderOperator]
  rw [htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht), hdrift]
  simp only [hhess, hA]
  rw [sum_half_symm_mul P _ hHs]

/-! ## Assembly -/

/-- **`DriftParabolicJetFromSupStatement d` over the two children.** Around each point of the
compact set take the cylinder `[s₀ - 2h, s₀ + h] × B̄(x₀, 2h)` (time first), apply the proved
drift cylinder estimate `exists_eventual_inner_mixed_jet_bound` with the symmetrized leading
coefficients, the drift `b^k e_k` and zero potential, recover full jets on the inner cylinder,
swap back and cover. -/
theorem driftParabolicJetFromSup_of_children {d : ℕ}
    (hSwap : DriftSwapUniformSmoothStatement d) (hSlice : DriftSliceOperatorStatement d) :
    DriftParabolicJetFromSupStatement d := by
  intro U W Ac bc f hU hfam hf hsup K hK hKU r
  apply eventually_bound_of_local hK (fun n q => ‖iteratedFDeriv ℝ r (f n) q‖)
  intro q₀ hq₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU q₀ (hKU hq₀)
  set x₀ := q₀.1 with hx₀
  set s₀ := q₀.2 with hs₀
  set h := ρ / 4 with hh
  have hh0 : 0 < h := by positivity
  let swp : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun p => (p.2, p.1)
  have hswc : Continuous swp := continuous_snd.prodMk continuous_fst
  let O : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Ioo (s₀ - 3 * h) (s₀ + 2 * h) ×ˢ ball x₀ (3 * h)
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Icc (s₀ - 3 * h) (s₀ + 2 * h) ×ˢ closedBall x₀ (3 * h)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hOQ : O ⊆ Q := Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hQU : ∀ p ∈ Q, (p.2, p.1) ∈ U := by
    intro p hp
    apply hball
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ((mem_closedBall.1 hp.2).trans_lt (by linarith)) ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2]
  have hswU : ∀ S ⊆ Q, swp '' S ⊆ U := by
    rintro S hS _ ⟨p, hp, rfl⟩
    exact hQU p (hS hp)
  have hev : ∀ᶠ n in atTop, swp '' Q ⊆ W n :=
    hfam.exhausts _ (hQc.image hswc) (hswU Q subset_rfl)
  -- the time-first data
  let A : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun n s y =>
    Matrix.of fun k l => (Ac n k l (y, s) + Ac n l k (y, s)) / 2
  let Bv : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun n s y k => bc n k (y, s)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let drift : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n s y => ∑ k, Bv n s y k • e k
  let c0 : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ => 0
  let u : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun n s y => f n (y, s)
  -- uniform smoothness of the coefficients on `O`
  have hEA : ∀ k l, EventuallyUniformlySmoothOn O (fun n p => Ac n k l (p.2, p.1)) :=
    fun k l => hSwap U W (fun n => Ac n k l) O Q hO hQc hOQ hQU hfam.isOpen hfam.exhausts
      (fun n => hfam.smooth_A n k l) fun K' h1 h2 r' =>
        (hfam.bound K' h1 h2 r').imp fun _ hC => hC.mono fun _ hi x hx => (hi x hx).1 k l
  have hEb : ∀ k, EventuallyUniformlySmoothOn O (fun n p => bc n k (p.2, p.1)) :=
    fun k => hSwap U W (fun n => bc n k) O Q hO hQc hOQ hQU hfam.isOpen hfam.exhausts
      (fun n => hfam.smooth_b n k) fun K' h1 h2 r' =>
        (hfam.bound K' h1 h2 r').imp fun _ hC => hC.mono fun _ hi x hx => (hi x hx).2 k
  have hES : ∀ k l, EventuallyUniformlySmoothOn O
      (fun n p => (Ac n k l (p.2, p.1) + Ac n l k (p.2, p.1)) / 2) := fun k l =>
    (((hEA k l).add hO (hEA l k)).const_mul hO (1 / 2)).congr fun _ _ => by ring
  have hE0 : EventuallyUniformlySmoothOn O
      (fun (_ : ℕ) (_ : ℝ × EuclideanSpace ℝ (Fin d)) => (0 : ℝ)) :=
    ⟨Eventually.of_forall fun _ => contDiffOn_const,
      fun _ _ _ _ => ⟨0, Eventually.of_forall fun _ _ _ => by simp⟩⟩
  -- the working cylinder `[s₀ - 2h, s₀ + h] × B̄(x₀, 2h)`
  have hab : s₀ - 2 * h < s₀ + h := by linarith
  have hcyl : Icc (s₀ - 2 * h) (s₀ + h) ×ˢ closedBall x₀ (2 * h) ⊆ O :=
    Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (closedBall_subset_ball (by linarith))
  have hsub : Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h) ⊆ O :=
    (Set.prod_mono subset_rfl ball_subset_closedBall).trans hcyl
  have hcylQ : Icc (s₀ - 2 * h) (s₀ + h) ×ˢ closedBall x₀ (2 * h) ⊆ Q := hcyl.trans hOQ
  have hcylc : IsCompact (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ closedBall x₀ (2 * h)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hJ : UniqueDiffOn ℝ (Icc (s₀ - 2 * h) (s₀ + h)) := uniqueDiffOn_Icc hab
  have hbigQ : Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (3 * h) ⊆ Q :=
    Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith)) ball_subset_closedBall
  have hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (u n))
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (3 * h)) := by
    filter_upwards [hev] with n hn
    exact (hf n).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p hp => hn ⟨p, hbigQ hp, rfl⟩
  have hAsm : ∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => A n p.1 p.2 i j)
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h)) :=
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hES i j).1).mono
      fun _ hn i j => (hn i j).mono hsub
  have hbsm : ∀ᶠ n in atTop, ∀ k, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => bc n k (p.2, p.1)) O :=
    Filter.eventually_all.2 fun k => (hEb k).1
  have hDsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (drift n))
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h)) := by
    filter_upwards [hbsm] with n hn
    exact ContDiffOn.sum fun k _ => ((hn k).mono hsub).smul contDiffOn_const
  have hcsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (c0 n))
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h)) :=
    Eventually.of_forall fun _ => contDiffOn_const
  have hherm : ∀ᶠ n in atTop, ∀ t ∈ Icc (s₀ - 2 * h) (s₀ + h), ∀ x ∈ ball x₀ (2 * h),
      (A n t x).IsHermitian :=
    Eventually.of_forall fun n t _ x _ => Matrix.IsHermitian.ext fun i j => by
      simp only [A, Matrix.of_apply, star_trivial]
      ring
  obtain ⟨ell, hell0, hellK⟩ := hfam.elliptic _ (hcylc.image hswc) (hswU _ hcylQ)
  have hellip : ∀ᶠ n in atTop, ∀ t ∈ Icc (s₀ - 2 * h) (s₀ + h), ∀ x ∈ ball x₀ (2 * h),
      ∀ z : Fin d → ℝ, ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A n t x i j * z i * z j := by
    filter_upwards [hellK] with n hn t ht x hx z
    have h1 := sum_half_symm_mul (fun k l => Ac n k l (x, t)) (fun k l => z k * z l)
      (fun _ _ => mul_comm _ _)
    calc ell * (∑ i, z i ^ 2)
        ≤ ∑ k, ∑ l, Ac n k l (x, t) * z k * z l :=
          hn (x, t) ⟨(t, x), ⟨ht, ball_subset_closedBall hx⟩, rfl⟩ z
      _ = ∑ i, ∑ j, A n t x i j * z i * z j := by
          simp only [A, Matrix.of_apply, mul_assoc] at h1 ⊢
          exact h1.symm
  have hpde : ∀ᶠ n in atTop, ∀ t ∈ Icc (s₀ - 2 * h) (s₀ + h), ∀ x ∈ ball x₀ (2 * h),
      cylinderOperator (s₀ - 2 * h) (s₀ + h) e (A n) (drift n) (u n) t x =
        c0 n t x * u n t x := by
    filter_upwards [hev] with n hn t ht x hx
    have hxW : (x, t) ∈ W n := hn ⟨(t, x), hcylQ ⟨ht, ball_subset_closedBall hx⟩, rfl⟩
    refine (hSlice (s₀ - 2 * h) (s₀ + h) t x (W n) (f n) (fun k l => Ac n k l (x, t)) (A n)
      (Bv n) hab ht (hfam.isOpen n) hxW (hf n) (fun _ _ => rfl)).trans ?_
    rw [hfam.eqn n (x, t) hxW]
    simp only [c0, zero_mul]
    ring
  obtain ⟨M, hM⟩ := hsup _ (hcylc.image hswc) (hswU _ hcylQ)
  have hbd : ∀ᶠ n in atTop, ∀ t ∈ Icc (s₀ - 2 * h) (s₀ + h), ∀ x ∈ closedBall x₀ (2 * h),
      |u n t x| ≤ max M 0 :=
    hM.mono fun _ hn t ht x hx =>
      (hn (x, t) ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_left _ _)
  -- coefficient mixed-jet bounds
  let Lk : Fin d → ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := fun k =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (e k)
  have hcoef : ∀ k m : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (s₀ - 2 * h) (s₀ + h), ∀ x ∈ ball x₀ (2 * h), ∀ i ≤ k, ∀ j ≤ m,
        (∀ l q, ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
          (fun s => A n s y l q) (Icc (s₀ - 2 * h) (s₀ + h)) t) x‖ ≤ Kc) ∧
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
          (fun s => drift n s y) (Icc (s₀ - 2 * h) (s₀ + h)) t) x‖ ≤ Kc ∧
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
          (fun s => c0 n s y) (Icc (s₀ - 2 * h) (s₀ + h)) t) x‖ ≤ Kc := by
    intro k m
    obtain ⟨BA, hBA⟩ := exists_eventual_bound_finset
      (Finset.range (k + 1) ×ˢ (Finset.range (m + 1) ×ˢ (Finset.univ ×ˢ Finset.univ)))
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h))
      (fun (ι : ℕ × ℕ × Fin d × Fin d) n p => ‖iteratedFDeriv ℝ ι.2.1 (fun y =>
        iteratedDerivWithin ι.1 (fun s => A n s y ι.2.2.1 ι.2.2.2)
          (Icc (s₀ - 2 * h) (s₀ + h)) p.1) p.2‖)
      (fun ι _ => eventual_mixed_bound_of_uniformlySmooth hO (hES ι.2.2.1 ι.2.2.2) hab hcyl
        ι.1 ι.2.1 hcylc)
    obtain ⟨BS, hBS⟩ := exists_eventual_bound_finset
      (Finset.range (k + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.univ))
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h))
      (fun (ι : ℕ × ℕ × Fin d) n p => ‖iteratedFDeriv ℝ ι.2.1 (fun y =>
        iteratedDerivWithin ι.1 (fun s => Bv n s y ι.2.2)
          (Icc (s₀ - 2 * h) (s₀ + h)) p.1) p.2‖)
      (fun ι _ => eventual_mixed_bound_of_uniformlySmooth hO (hEb ι.2.2) hab hcyl
        ι.1 ι.2.1 hcylc)
    obtain ⟨Bc, hBc⟩ := exists_eventual_bound_finset
      (Finset.range (k + 1) ×ˢ Finset.range (m + 1))
      (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h))
      (fun (ι : ℕ × ℕ) n p => ‖iteratedFDeriv ℝ ι.2 (fun y =>
        iteratedDerivWithin ι.1 (fun s => c0 n s y) (Icc (s₀ - 2 * h) (s₀ + h)) p.1) p.2‖)
      (fun ι _ => eventual_mixed_bound_of_uniformlySmooth hO hE0 hab hcyl ι.1 ι.2 hcylc)
    let BD := ∑ k : Fin d, ‖Lk k‖ * BS
    refine ⟨max (max BA BD) (max Bc 0), le_max_of_le_right (le_max_right _ _), ?_⟩
    filter_upwards [hBA, hBS, hBc, hbsm] with n hnA hnS hnc hnsm t ht x hx i hi j hj
    have hp : (t, x) ∈ Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h) := ⟨ht, hx⟩
    refine ⟨fun l q => ?_, ?_, ?_⟩
    · exact (hnA (i, j, l, q) (by simp [Finset.mem_product]; omega) (t, x) hp).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hsm : ∀ k' ∈ (Finset.univ : Finset (Fin d)), ContDiffOn ℝ ∞
          (Function.uncurry fun s y => Lk k' (Bv n s y k'))
          (Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (2 * h)) := fun k' _ =>
        (Lk k').contDiff.comp_contDiffOn ((hnsm k').mono hsub)
      have hsum := RicciFlow.Analysis.Calculus.norm_mixed_jet_sum_le hJ isOpen_ball
        Finset.univ _ hsm ht hx i j
      refine (le_trans (le_of_eq rfl) hsum).trans ?_
      refine le_trans ?_ ((le_max_right BA BD).trans (le_max_left _ _))
      refine Finset.sum_le_sum fun k' _ => ?_
      rw [RicciFlow.Analysis.Calculus.mixed_jet_clm_comp (Lk k') hJ isOpen_ball
        (f := fun s y => Bv n s y k') ((hnsm k').mono hsub) i j ht hx]
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_left (hnS (i, j, k') (by simp [Finset.mem_product]; omega)
          (t, x) hp) (norm_nonneg _))
    · exact (hnc (i, j) (by simp [Finset.mem_product]; omega) (t, x) hp).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  -- mixed jets on the inner cylinder `[s₀ - h, s₀ + h] × B̄(x₀, h)`
  have hmix : ∀ k j : ℕ, ∃ Cm : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (s₀ - h) (s₀ + h), ∀ x ∈ closedBall x₀ h,
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun s => u n s y)
          (Icc (s₀ - h) (s₀ + h)) t) x‖ ≤ Cm := by
    intro k j
    obtain ⟨Kc, hKc0, hKc⟩ := hcoef k (j + 2 * k)
    exact exists_eventual_inner_mixed_jet_bound (a := s₀ - 2 * h) (a₁ := s₀ - h)
      (b := s₀ + h) (R := 2 * h) (r := h) (M := max M 0)
      (by linarith) (by linarith) (by linarith) hell0 hKc0 (le_max_right M 0) x₀
      isOpen_ball (closedBall_subset_ball (by linarith)) e A drift c0 u k j hu hAsm hDsm
      hcsm hherm hellip
      (hKc.mono fun _ hn t ht x hx i hi j hj l q => (hn t ht x hx i hi j hj).1 l q)
      (hKc.mono fun _ hn t ht x hx i hi j hj => (hn t ht x hx i hi j hj).2.1)
      (hKc.mono fun _ hn t ht x hx i hi j hj => (hn t ht x hx i hi j hj).2.2)
      hpde hbd
  choose Cm hCm using hmix
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (r + 1), ∀ j ∈ Finset.range (r + 1),
      ∀ t ∈ Icc (s₀ - h) (s₀ + h), ∀ x ∈ closedBall x₀ h,
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun s => u n s y)
          (Icc (s₀ - h) (s₀ + h)) t) x‖ ≤ Cm k j :=
    (eventually_all_finset _).2 fun k _ => (eventually_all_finset _).2 fun j _ => hCm k j
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hall.and hu)
  have hJ' : UniqueDiffOn ℝ (Icc (s₀ - h) (s₀ + h)) := uniqueDiffOn_Icc (by linarith)
  have hinS : Icc (s₀ - h) (s₀ + h) ×ˢ ball x₀ h ⊆
      Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (3 * h) :=
    Set.prod_mono (Icc_subset_Icc (by linarith) le_rfl) (ball_subset_ball (by linarith))
  obtain ⟨Bd, -, hBd⟩ := exists_full_jet_bound_of_mixed_le
    (S := Icc (s₀ - h) (s₀ + h) ×ˢ ball x₀ h) hJ'
    (fun t ht => by
      rw [interior_Icc, closure_Ioo (by linarith : s₀ - h ≠ s₀ + h)]
      exact ht)
    isOpen_ball subset_rfl (fun i : {n : ℕ // N ≤ n} => u i.1)
    (fun i => (hN i.1 i.2).2.mono hinS) r
    (fun k j hkj => ⟨Cm k j, (Cm k j).coe_nonneg, fun i q hq =>
      (hN i.1 i.2).1 k (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega))
        q.1 hq.1 q.2 (ball_subset_closedBall hq.2)⟩)
  let V : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | (q.2, q.1) ∈ Ioo (s₀ - h) (s₀ + h) ×ˢ ball x₀ h}
  have hV : V ∈ 𝓝 q₀ :=
    ((isOpen_Ioo.prod isOpen_ball).preimage (continuous_snd.prodMk continuous_fst)).mem_nhds
      ⟨⟨by linarith, by linarith⟩, mem_ball_self hh0⟩
  refine ⟨V, hV, Bd, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn y hy
  have hyS : (y.2, y.1) ∈ Icc (s₀ - h) (s₀ + h) ×ˢ ball x₀ h :=
    ⟨Ioo_subset_Icc_self hy.1, hy.2⟩
  have hnh : Icc (s₀ - 2 * h) (s₀ + h) ×ˢ ball x₀ (3 * h) ∈ 𝓝 (y.2, y.1) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith [hy.1.1]) (by linarith [hy.1.2]))
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy.2))
  have hb' := hBd ⟨n, hn⟩ (y.2, y.1) hyS
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hJ'.prod isOpen_ball.uniqueDiffOn)
    (((hN n hn).2.contDiffAt hnh).of_le (by exact_mod_cast le_top)) hyS] at hb'
  let sw := LinearIsometryEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hfun : Function.uncurry (u n) = f n ∘ sw := rfl
  rw [hfun, sw.norm_iteratedFDeriv_comp_right] at hb'
  exact hb'

/-- **Interior jet bounds for drift parabolic equations from a `C⁰` bound** (the frozen
generic child (a2-ii)), proved outright. -/
theorem driftParabolicJetFromSup (d : ℕ) : DriftParabolicJetFromSupStatement d :=
  driftParabolicJetFromSup_of_children (driftSwapUniformSmooth d) (driftSliceOperator d)

end RicciFlow.Analysis.Heat.DriftParabolic
