/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.ExhaustionAffineLimits
import RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Linear and heat limits of sequences with jet bounds

Two compactness theorems on Euclidean space, used for the coordinates of the centred flat core
(Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7128–7135 and 7147).

* `exists_subseq_linear_limit`: functions on balls with eventual bounds on all derivatives,
  second derivatives tending to `0`, gradient Gram matrix at `0` tending to the identity and
  values at `0` tending to `0` converge smoothly on compact sets, along a subsequence, to
  `x ↦ ⟪v j, x⟫` with `v` orthonormal.
* `exists_subseq_heat_limit`: functions on `[-1/10, 1/10] × ℝⁿ` with eventual bounds on all
  joint derivatives, a uniform linear growth bound on `[-1/16, 0]` and Euclidean heat defect
  `∂_σ f - Δ f` tending to `0` converge along a subsequence, at every slice `σ ∈ [-1/16, 0]`
  and with all spatial derivatives, to a linear-growth solution of the heat equation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RicciFlow.Analysis.Heat.EuclideanJetLimits

open RicciFlow.Analysis.Calculus RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness
open RicciFlow.Analysis.Parabolic.LocalCylinder

section Curry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first derivative read through `continuousMultilinearCurryFin1`. -/
theorem fderiv_eq_curry_iteratedFDeriv_one (g : V → ℝ) (x : V) :
    fderiv ℝ g x = continuousMultilinearCurryFin1 ℝ V ℝ (iteratedFDeriv ℝ 1 g x) := by
  have h : iteratedFDeriv ℝ 1 g x = (continuousMultilinearCurryFin1 ℝ V ℝ).symm (fderiv ℝ g x) :=
    by
      ext m
      simp [iteratedFDeriv_one_apply]
  rw [h, LinearIsometryEquiv.apply_symm_apply]

/-- The first derivative within a set read through `continuousMultilinearCurryFin1`. -/
theorem fderivWithin_eq_curry_iteratedFDerivWithin_one {g : V → ℝ} {s : Set V} {x : V}
    (hs : UniqueDiffWithinAt ℝ s x) :
    fderivWithin ℝ g s x =
      continuousMultilinearCurryFin1 ℝ V ℝ (iteratedFDerivWithin ℝ 1 g s x) := by
  have h : iteratedFDerivWithin ℝ 1 g s x =
      (continuousMultilinearCurryFin1 ℝ V ℝ).symm (fderivWithin ℝ g s x) := by
    ext m
    rw [iteratedFDerivWithin_one_apply hs]
    simp
  rw [h, LinearIsometryEquiv.apply_symm_apply]

end Curry

section Linear
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **Linear limits.** Eventual bounds on all derivatives on balls, second derivatives tending
to `0` locally uniformly, gradient Gram matrix at `0` tending to the identity and values at `0`
tending to `0` give a subsequence converging smoothly on compact sets to `x ↦ ⟪v j, x⟫` with
`v` orthonormal. -/
theorem exists_subseq_linear_limit (f : ι → ℕ → V → ℝ)
    (hJ : ∀ (n : ℕ) (j : ι),
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f j i) (Metric.ball (0 : V) (n + 2))) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : V) (n + 1),
        ‖iteratedFDeriv ℝ k (f j i) x‖ ≤ C)
    (hH : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : V) R, ∀ j,
      ‖iteratedFDeriv ℝ 2 (f j i) x‖ ≤ ε)
    (hG : ∀ j k, Tendsto (fun i => inner ℝ (gradient (f j i) 0) (gradient (f k i) 0)) atTop
      (𝓝 (if j = k then 1 else 0)))
    (hP : ∀ j, Tendsto (fun i => f j i 0) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ι → V, Orthonormal ℝ v ∧
      ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j,
        ‖iteratedFDeriv ℝ m (fun z => f j (ψ i) z - inner ℝ (v j) z) x‖ ≤ ε := by
  set W : ℕ → Set V := fun n => Metric.ball 0 (n + 2) with hWdef
  set Q : ℕ → Set V := fun n => Metric.closedBall 0 (n + 1) with hQdef
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hQi : ∀ n, (interior (Q n)).Nonempty := fun n =>
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hpos n))⟩
  have hQu : ∀ n, UniqueDiffOn ℝ (Q n) := fun n =>
    uniqueDiffOn_convex (convex_closedBall _ _) (hQi n)
  have hQW : ∀ n, Q n ⊆ W n := fun n => Metric.closedBall_subset_ball (by linarith)
  obtain ⟨ψ, u, hψ, hu⟩ := exists_exhaustion_smooth_limits W Q (fun n => Metric.isOpen_ball)
    (fun n => convex_closedBall _ _) (fun n => isCompact_closedBall _ _) hQi
    (fun n => by
      simp only [hQdef]
      rw [interior_closedBall _ (hpos n).ne', closure_ball _ (hpos n).ne'])
    hQW f (fun j n => (hJ n j).1) (fun j n k => (hJ n j).2 k)
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have h0Q : ∀ n, (0 : V) ∈ Q n := fun n => Metric.mem_closedBall_self (hpos n).le
  have hlim : ∀ j n k, ∀ x ∈ Q n, Tendsto (fun i => iteratedFDeriv ℝ k (f j (ψ i)) x) atTop
      (𝓝 (iteratedFDerivWithin ℝ k (u j n) (Q n) x)) := fun j n k x hx =>
    ((hu j n).2.2 k).tendsto_at hx
  -- the limits have vanishing second derivative
  have h2 : ∀ j n, ∀ x ∈ Q n, iteratedFDerivWithin ℝ 2 (u j n) (Q n) x = 0 := by
    intro j n x hx
    refine eq_zero_of_tendsto_of_eventually_norm_le (hlim j n 2 x hx) fun ε hε => ?_
    exact (hψt.eventually (hH (n + 1) ε hε)).mono fun i hi => hi x hx j
  -- the first derivative at `0` does not depend on the ball
  set v : ι → V := fun j =>
    (InnerProductSpace.toDual ℝ V).symm (fderivWithin ℝ (u j 0) (Q 0) 0) with hvdef
  have hd1 : ∀ j n, fderivWithin ℝ (u j n) (Q n) 0 = fderivWithin ℝ (u j 0) (Q 0) 0 := by
    intro j n
    rw [fderivWithin_eq_curry_iteratedFDerivWithin_one ((hQu n) 0 (h0Q n)),
      fderivWithin_eq_curry_iteratedFDerivWithin_one ((hQu 0) 0 (h0Q 0)),
      tendsto_nhds_unique (hlim j n 1 0 (h0Q n)) (hlim j 0 1 0 (h0Q 0))]
  -- the value at `0` is `0`
  have hv0 : ∀ j n, u j n 0 = 0 := fun j n =>
    tendsto_nhds_unique (((hu j n).2.1).tendsto_at (h0Q n)) ((hP j).comp hψt)
  -- the limits are linear
  have hlin : ∀ j n, ∀ x ∈ Q n, u j n x = inner ℝ (v j) x := by
    intro j n x hx
    rw [eqOn_affine_of_iteratedFDerivWithin_two_eq_zero (convex_closedBall _ _) (hQu n)
      (hu j n).1 (h2 j n) (h0Q n) x hx, hv0, hd1, sub_zero, zero_add, hvdef,
      InnerProductSpace.toDual_symm_apply]
  -- orthonormality
  have hgrad : ∀ j, Tendsto (fun i => gradient (f j (ψ i)) 0) atTop (𝓝 (v j)) := by
    intro j
    have hc := ((((InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (continuousMultilinearCurryFin1 ℝ V ℝ).continuous).tendsto _).comp (hlim j 0 1 0 (h0Q 0)))
    have hl : (fun i => gradient (f j (ψ i)) 0) = fun i => (InnerProductSpace.toDual ℝ V).symm
        (continuousMultilinearCurryFin1 ℝ V ℝ (iteratedFDeriv ℝ 1 (f j (ψ i)) 0)) := by
      funext i
      rw [gradient, fderiv_eq_curry_iteratedFDeriv_one]
    have hr : v j = (InnerProductSpace.toDual ℝ V).symm
        (continuousMultilinearCurryFin1 ℝ V ℝ (iteratedFDerivWithin ℝ 1 (u j 0) (Q 0) 0)) := by
      rw [hvdef]
      simp only
      rw [fderivWithin_eq_curry_iteratedFDerivWithin_one ((hQu 0) 0 (h0Q 0))]
    rw [hl, hr]
    exact hc
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    exact tendsto_nhds_unique ((hgrad j).inner (hgrad k)) ((hG j k).comp hψt)
  -- smooth convergence on compact sets
  refine ⟨ψ, hψ, v, horth, fun K hK m ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hKn : K ⊆ Metric.ball 0 (n + 1) :=
    hR.trans (Metric.closedBall_subset_ball (by linarith))
  have hev : ∀ j, ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f j (ψ i)) (W n) ∧ ∀ x ∈ Q n,
      dist (iteratedFDerivWithin ℝ m (u j n) (Q n) x) (iteratedFDeriv ℝ m (f j (ψ i)) x) < ε :=
    fun j => (hψt.eventually (hJ n j).1).and
      (Metric.tendstoUniformlyOn_iff.mp ((hu j n).2.2 m) ε hε)
  filter_upwards [Filter.eventually_all.mpr hev] with i hi x hx j
  obtain ⟨hcd, hd⟩ := hi j
  have hxQ : x ∈ Q n := Metric.ball_subset_closedBall (hKn hx)
  have hxW : x ∈ W n := hQW n hxQ
  have hfa : ContDiffAt ℝ m (f j (ψ i)) x :=
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hxW)).of_le (by exact_mod_cast le_top)
  have hla : ContDiff ℝ ∞ (fun z : V => inner ℝ (v j) z) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  have hlaAt : ContDiffAt ℝ m (fun z : V => inner ℝ (v j) z) x :=
    hla.contDiffAt.of_le (by exact_mod_cast le_top)
  have heq : iteratedFDerivWithin ℝ m (u j n) (Q n) x =
      iteratedFDeriv ℝ m (fun z => inner ℝ (v j) z) x := by
    rw [iteratedFDerivWithin_congr (fun y hy => hlin j n y hy) hxQ m]
    exact iteratedFDerivWithin_eq_iteratedFDeriv (hQu n) hlaAt hxQ
  have hfun : (fun z => f j (ψ i) z - inner ℝ (v j) z) =
      f j (ψ i) - fun z => inner ℝ (v j) z := rfl
  rw [hfun, iteratedFDeriv_sub_apply hfa hlaAt, ← heq, ← dist_eq_norm, dist_comm]
  exact (hd x hxQ).le

end Linear

section Heat
variable {n : ℕ} {ι : Type*} [Finite ι]

/-- **Heat limits.** Eventual bounds on all joint derivatives on `[-1/10, 1/10] × B(0, N + 1)`,
a uniform linear growth bound on `[-1/16, 0]` and Euclidean heat defect tending to `0` give a
subsequence and linear-growth heat solutions `F j` on `[-1/16, 0]` such that, at every slice
`σ ∈ [-1/16, 0]`, the slices converge smoothly on compact sets to `F j σ`. -/
theorem exists_subseq_heat_limit (f : ι → ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hJ : ∀ (N : ℕ) (j : ι),
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f j i)
        (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2))) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1),
        ‖iteratedFDeriv ℝ k (f j i) q‖ ≤ C)
    (hgrowth : ∃ C : ℝ, ∀ R : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 16 : ℝ) 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ j,
        |f j i (σ, x)| ≤ C * (1 + ‖x‖))
    (hheat : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ j,
      |fderiv ℝ (f j i) q (1, 0) - ∑ a, iteratedFDeriv ℝ 2 (f j i) q
        ![(0, EuclideanSpace.basisFun (Fin n) ℝ a), (0, EuclideanSpace.basisFun (Fin n) ℝ a)]|
        ≤ ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : ι → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, IsLinearGrowthHeatSolution (-1 / 16) 0 (F j)) ∧
      ∀ σ ∈ Icc (-1 / 16 : ℝ) 0, ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j,
          ‖iteratedFDeriv ℝ m (fun z => f j (ψ i) (σ, z) - F j σ z) x‖ ≤ ε := by
  set W : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun N => Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball 0 (N + 2) with hWdef
  set Q : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun N => Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ Metric.closedBall 0 (N + 1) with hQdef
  set O : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun N => Ioo (-1 / 10 : ℝ) (1 / 10) ×ˢ Metric.ball 0 (N + 1) with hOdef
  have hpos : ∀ N : ℕ, (0 : ℝ) < N + 1 := fun N => by positivity
  have hOQ : ∀ N, O N ⊆ Q N := fun N =>
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hOW : ∀ N, O N ⊆ W N := fun N =>
    prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
      (Metric.ball_subset_ball (by linarith))
  have hOopen : ∀ N, IsOpen (O N) := fun N => isOpen_Ioo.prod Metric.isOpen_ball
  have hintQ : ∀ N, interior (Q N) = O N := fun N => by
    simp only [hQdef, hOdef]
    rw [interior_prod_eq, interior_Icc, interior_closedBall _ (hpos N).ne']
  have h0O : ∀ N, ((0, 0) : ℝ × EuclideanSpace ℝ (Fin n)) ∈ O N := fun N =>
    ⟨⟨by norm_num, by norm_num⟩, Metric.mem_ball_self (hpos N)⟩
  have hQi : ∀ N, (interior (Q N)).Nonempty := fun N => by
    rw [hintQ]
    exact ⟨_, h0O N⟩
  have hQconv : ∀ N, Convex ℝ (Q N) := fun N => (convex_Icc _ _).prod (convex_closedBall _ _)
  have hQu : ∀ N, UniqueDiffOn ℝ (Q N) := fun N => uniqueDiffOn_convex (hQconv N) (hQi N)
  have hQW : ∀ N, Q N ⊆ W N := fun N =>
    prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨ψ, u, hψ, hu⟩ := exists_exhaustion_smooth_limits W Q
    (fun N => isOpen_Ioo.prod Metric.isOpen_ball) hQconv
    (fun N => isCompact_Icc.prod (isCompact_closedBall _ _)) hQi
    (fun N => by
      rw [hintQ]
      simp only [hQdef, hOdef]
      rw [closure_prod_eq, closure_Ioo (by norm_num), closure_ball _ (hpos N).ne'])
    hQW f (fun j N => (hJ N j).1) (fun j N k => (hJ N j).2 k)
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      F = fun j σ x => u j ⌈‖x‖⌉₊ (σ, x) := ⟨_, rfl⟩
  -- membership and consistency
  have hmemQ : ∀ q : ℝ × EuclideanSpace ℝ (Fin n), q.1 ∈ Icc (-1 / 10 : ℝ) (1 / 10) →
      q ∈ Q ⌈‖q.2‖⌉₊ := fun q hq =>
    ⟨hq, mem_closedBall_zero_iff.mpr ((Nat.le_ceil _).trans (by linarith))⟩
  have hmemO : ∀ q : ℝ × EuclideanSpace ℝ (Fin n), q.1 ∈ Ioo (-1 / 10 : ℝ) (1 / 10) →
      q ∈ O ⌈‖q.2‖⌉₊ := fun q hq =>
    ⟨hq, mem_ball_zero_iff.mpr ((Nat.le_ceil _).trans_lt (by linarith))⟩
  have hcons : ∀ j N M q, q ∈ Q N → q ∈ Q M → u j N q = u j M q := fun j N M q h1 h2 =>
    tendsto_nhds_unique (((hu j N).2.1).tendsto_at h1) (((hu j M).2.1).tendsto_at h2)
  have hGu : ∀ j N, ∀ q ∈ O N, F j q.1 q.2 = u j N q := by
    intro j N q hq
    rw [hF]
    change u j ⌈‖q.2‖⌉₊ (q.1, q.2) = u j N q
    rw [Prod.mk.eta]
    exact hcons j _ N q (hmemQ q (Ioo_subset_Icc_self hq.1)) (hOQ N hq)
  have hGev : ∀ j N, ∀ q ∈ O N,
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) =ᶠ[𝓝 q] u j N := fun j N q hq =>
    Filter.eventually_of_mem ((hOopen N).mem_nhds hq) fun q' hq' => hGu j N q' hq'
  have huAt : ∀ j N, ∀ q ∈ O N, ContDiffAt ℝ ∞ (u j N) q := fun j N q hq =>
    (hu j N).1.contDiffAt (Filter.mem_of_superset ((hOopen N).mem_nhds hq) (hOQ N))
  have hGAt : ∀ j N, ∀ q ∈ O N,
      ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q :=
    fun j N q hq => (huAt j N q hq).congr_of_eventuallyEq (hGev j N q hq)
  have hGAt' : ∀ j, ∀ q : ℝ × EuclideanSpace ℝ (Fin n), q.1 ∈ Ioo (-1 / 10 : ℝ) (1 / 10) →
      ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q :=
    fun j q hq => hGAt j _ q (hmemO q hq)
  have hGder : ∀ j N k, ∀ q ∈ O N,
      iteratedFDeriv ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q =
        iteratedFDerivWithin ℝ k (u j N) (Q N) q := by
    intro j N k q hq
    rw [((hGev j N q hq).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDerivWithin_eq_iteratedFDeriv (hQu N)
        ((huAt j N q hq).of_le (by exact_mod_cast le_top)) (hOQ N hq)]
  have hconvO : ∀ j N k, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f j (ψ i)))
      (iteratedFDeriv ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2)) atTop
      (O N) := fun j N k =>
    (((hu j N).2.2 k).mono (hOQ N)).congr_right fun q hq => (hGder j N k q hq).symm
  have hpt : ∀ j k, ∀ q : ℝ × EuclideanSpace ℝ (Fin n), q.1 ∈ Ioo (-1 / 10 : ℝ) (1 / 10) →
      Tendsto (fun i => iteratedFDeriv ℝ k (f j (ψ i)) q) atTop
        (𝓝 (iteratedFDeriv ℝ k (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q)) :=
    fun j k q hq => (hconvO j _ k).tendsto_at (hmemO q hq)
  have hval : ∀ j, ∀ q : ℝ × EuclideanSpace ℝ (Fin n), q.1 ∈ Ioo (-1 / 10 : ℝ) (1 / 10) →
      Tendsto (fun i => f j (ψ i) q) atTop (𝓝 (F j q.1 q.2)) := by
    intro j q hq
    rw [hGu j _ q (hmemO q hq)]
    exact ((hu j _).2.1).tendsto_at (hOQ _ (hmemO q hq))
  have hIcc : ∀ t ∈ Icc (-1 / 16 : ℝ) 0, t ∈ Ioo (-1 / 10 : ℝ) (1 / 10) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the limit equation
  have hlimheat : ∀ j, ∀ q : ℝ × EuclideanSpace ℝ (Fin n),
      q.1 ∈ Ioo (-1 / 10 : ℝ) (1 / 10) →
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q (1, 0) -
        ∑ a, iteratedFDeriv ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q
          ![(0, EuclideanSpace.basisFun (Fin n) ℝ a),
            (0, EuclideanSpace.basisFun (Fin n) ℝ a)] = 0 := by
    intro j q hq
    have h1 := ((continuous_eval_const (![((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))] :
      Fin 1 → ℝ × EuclideanSpace ℝ (Fin n))).tendsto _).comp (hpt j 1 q hq)
    simp only [Function.comp_def, iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h1
    have h2 : ∀ a : Fin n, Tendsto (fun i => iteratedFDeriv ℝ 2 (f j (ψ i)) q
        ![(0, EuclideanSpace.basisFun (Fin n) ℝ a), (0, EuclideanSpace.basisFun (Fin n) ℝ a)])
        atTop (𝓝 (iteratedFDeriv ℝ 2
          (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q
          ![(0, EuclideanSpace.basisFun (Fin n) ℝ a),
            (0, EuclideanSpace.basisFun (Fin n) ℝ a)])) := fun a =>
      ((continuous_eval_const _).tendsto _).comp (hpt j 2 q hq)
    refine eq_zero_of_tendsto_of_eventually_norm_le (h1.sub (tendsto_finsetSum _
      fun a _ => h2 a)) fun ε hε => ?_
    refine (hψt.eventually (hheat ‖q.2‖ ε hε)).mono fun i hi => ?_
    rw [Real.norm_eq_abs]
    exact hi q ⟨Ioo_subset_Icc_self hq, mem_closedBall_zero_iff.mpr le_rfl⟩ j
  obtain ⟨C, hC⟩ := hgrowth
  refine ⟨ψ, hψ, F, fun j => ⟨?_, ?_, ?_, ?_, C, ?_⟩, ?_⟩
  · -- continuity
    intro q hq
    exact (hGAt' j q (hIcc q.1 hq.1)).continuousAt.continuousWithinAt
  · -- time differentiability
    intro t ht x
    have hd := ((hGAt' j (t, x) (hIcc t ⟨ht.1.le, ht.2⟩)).differentiableAt (by simp)).comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)))
        t)
    exact hd.differentiableWithinAt
  · -- spatial regularity
    intro t ht x
    exact ((hGAt' j (t, x) (hIcc t ⟨ht.1.le, ht.2⟩)).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).comp x
      (by fun_prop : ContDiffAt ℝ 2 (fun z => ((t, z) : ℝ × EuclideanSpace ℝ (Fin n))) x)
  · -- the equation
    intro t ht x
    have htI : t ∈ Ioo (-1 / 10 : ℝ) (1 / 10) := hIcc t ⟨ht.1.le, ht.2⟩
    have hS : IsOpen (Ioo (-1 / 10 : ℝ) (1 / 10) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
      isOpen_Ioo.prod isOpen_univ
    have hSd : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2)
        (Ioo (-1 / 10 : ℝ) (1 / 10) ×ˢ univ) := fun q hq =>
      (hGAt' j q hq.1).contDiffWithinAt
    have hmem : ((t, x) : ℝ × EuclideanSpace ℝ (Fin n)) ∈
        Ioo (-1 / 10 : ℝ) (1 / 10) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨htI, mem_univ _⟩
    unfold cylinderOperator
    rw [derivWithin_Icc_prod_slice ((hGAt' j (t, x) htI).differentiableAt (by simp))
      (by norm_num) ⟨ht.1.le, ht.2⟩]
    simp only [fderiv_fderiv_prod_slice hS hSd t x hmem, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zero, sub_zero]
    exact hlimheat j (t, x) htI
  · -- linear growth
    intro t ht x
    refine le_of_tendsto (hval j (t, x) (hIcc t ht)).abs ?_
    exact (hψt.eventually (hC ‖x‖)).mono fun i hi =>
      hi t ht x (mem_closedBall_zero_iff.mpr le_rfl) j
  · -- convergence at every slice
    intro σ hσ K hK m ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_ge R
    have hKN : K ⊆ Metric.ball 0 (N + 1) :=
      hR.trans (Metric.closedBall_subset_ball (by linarith))
    have hev : ∀ j, ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f j (ψ i)) (W N) ∧ ∀ q ∈ O N,
        dist (iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) q)
          (iteratedFDeriv ℝ m (f j (ψ i)) q) < ε :=
      fun j => (hψt.eventually (hJ N j).1).and
        (Metric.tendstoUniformlyOn_iff.mp (hconvO j N m) ε hε)
    filter_upwards [Filter.eventually_all.mpr hev] with i hi x hx j
    obtain ⟨hcd, hd⟩ := hi j
    have hq : ((σ, x) : ℝ × EuclideanSpace ℝ (Fin n)) ∈ O N := ⟨hIcc σ hσ, hKN hx⟩
    have hH : ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => f j (ψ i) q - F j q.1 q.2) (O N) :=
      (hcd.mono (hOW N)).sub fun q hq' => (hGAt j N q hq').contDiffWithinAt
    have hb : ‖iteratedFDeriv ℝ m (fun z => f j (ψ i) (σ, z) - F j σ z) x‖ ≤
        ‖iteratedFDeriv ℝ m
          (fun q : ℝ × EuclideanSpace ℝ (Fin n) => f j (ψ i) q - F j q.1 q.2) (σ, x)‖ :=
      norm_iteratedFDeriv_prod_slice_le (hOopen N) hH σ x hq m
    have hfa : ContDiffAt ℝ m (f j (ψ i)) (σ, x) :=
      (hcd.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds (hOW N hq))).of_le
        (by exact_mod_cast le_top)
    have hGa : ContDiffAt ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2) (σ, x) :=
      (hGAt j N _ hq).of_le (by exact_mod_cast le_top)
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => f j (ψ i) q - F j q.1 q.2) =
        f j (ψ i) - fun q : ℝ × EuclideanSpace ℝ (Fin n) => F j q.1 q.2 := rfl
    rw [hfun, iteratedFDeriv_sub_apply hfa hGa, ← dist_eq_norm, dist_comm] at hb
    exact hb.trans (hd _ hq).le

end Heat

end RicciFlow.Analysis.Heat.EuclideanJetLimits
