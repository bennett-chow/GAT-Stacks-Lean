/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CriticalPointPersistence
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.LocalExtr

/-!
# Quantitative maxima from negative scalar Hessians

The quadratic estimate uses the actual Hessian of a scalar function. In finite
dimension, strict negativity of the base Hessian supplies both a uniform
coercivity constant and the isomorphism needed for critical-point persistence.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform upper bound on the actual Hessian gives a quadratic deficit from
a critical point along every segment in a convex set. -/
theorem quadratic_deficit_of_hessian_le
    (f : E → ℝ) {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ 2 f y) {a x : E} (ha : a ∈ s) (hx : x ∈ s)
    (hcrit : fderiv ℝ f a = 0) (μ : ℝ)
    (hH : ∀ y ∈ s, ∀ v : E,
      (fderiv ℝ (fderiv ℝ f) y) v v ≤ -μ * ‖v‖ ^ 2) :
    f x ≤ f a - μ / 2 * ‖x - a‖ ^ 2 := by
  let v := x - a
  let γ : ℝ → E := fun t => a + t • v
  let g : ℝ → ℝ := fun t => f (γ t)
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [γ, one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add a
  have hγs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ s := by
    exact hs.add_smul_mem ha (by simpa [v] using hx) ht
  have hgd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((fderiv ℝ f (γ t)) v) t :=
    ((hf (γ t) (hγs t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hgs : ContDiffOn ℝ 2 g (uIcc (0 : ℝ) 1) := by
    intro t ht
    apply ContDiffAt.contDiffWithinAt
    exact (hf (γ t) (hγs t (by simpa using ht))).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (n := 1) (by norm_num : (0 : ℝ) ≠ 1) (by convert hgs using 1; norm_num)
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa using ht
  have hevent : deriv g =ᶠ[𝓝 t] fun u => (fderiv ℝ f (γ u)) v := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    exact (hgd u ⟨hu.1.le, hu.2.le⟩).deriv
  have hHd := (((hf (γ t) (hγs t ⟨ht'.1.le, ht'.2.le⟩)).fderiv_right
    (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsecond : HasDerivAt (deriv g) ((fderiv ℝ (fderiv ℝ f) (γ t)) v v) t := by
    have h := (hHd.comp_hasDerivAt t (hγ t)).clm_apply (hasDerivAt_const t v)
    simp only [map_zero, add_zero] at h
    exact h.congr_of_eventuallyEq hevent
  have hz : derivWithin g (uIcc (0 : ℝ) 1) 0 = 0 := by
    have h := (hgd 0 (by simp)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc (by norm_num : (0 : ℝ) ≠ 1) 0 (by simp))
    simpa [γ, hcrit] using h
  have htaylor : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = f a := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.reduceAdd,
      iteratedDerivWithin_one]
    rw [hz]
    simp [g, γ]
  rw [htaylor] at he
  have he' : f x - f a = (fderiv ℝ (fderiv ℝ f) (γ t)) v v / 2 := by
    simpa [iteratedDeriv_succ, hsecond.deriv, g, γ, v] using he
  have hle := hH (γ t) (hγs t ⟨ht'.1.le, ht'.2.le⟩) v
  dsimp [v] at he' hle
  linarith

section FiniteDimension

variable [FiniteDimensional ℝ E]

/-- Strict negativity of a continuous bilinear form in finite dimension gives
a uniform norm-squared bound. The statement also covers the zero space. -/
theorem exists_coercivity_of_negative
    (H : E →L[ℝ] (E →L[ℝ] ℝ)) (hH : ∀ v : E, v ≠ 0 → H v v < 0) :
    ∃ μ > 0, ∀ v : E, H v v ≤ -μ * ‖v‖ ^ 2 := by
  have hc : Continuous (fun v : E => -(H v v)) :=
    (H.continuous.clm_apply continuous_id).neg
  obtain ⟨μ, hμ, hbound⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    hc.continuousOn (a := 0) (by
      intro v hv
      have hn : ‖v‖ = 1 := by simpa using hv
      exact neg_pos.mpr (hH v (by intro he; simp [he] at hn)))
  refine ⟨μ, hμ, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hu : NormedSpace.normalize v ∈ sphere (0 : E) 1 := by
    simpa using NormedSpace.norm_normalize hv
  have h := mul_le_mul_of_nonneg_left (hbound _ hu) (sq_nonneg ‖v‖)
  have he : H v v = ‖v‖ ^ 2 * H (NormedSpace.normalize v) (NormedSpace.normalize v) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [he]
  nlinarith

/-- A strictly negative continuous bilinear form on a finite-dimensional real
space induces a continuous linear equivalence with the continuous dual. -/
theorem exists_equiv_of_negative
    (H : E →L[ℝ] (E →L[ℝ] ℝ)) (hH : ∀ v : E, v ≠ 0 → H v v < 0) :
    ∃ A : E ≃L[ℝ] (E →L[ℝ] ℝ), H = A.toContinuousLinearMap := by
  have hi : Function.Injective H := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv0
    have h := hH v hv0
    have hzero : H v = 0 := hv
    rw [hzero] at h
    norm_num at h
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq]
  let A := (H.toLinearMap.linearEquivOfInjective hi hdim).toContinuousLinearEquiv
  exact ⟨A, rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem quadratic_bound_of_norm_sub_le
    (H K : E →L[ℝ] (E →L[ℝ] ℝ)) (μ δ : ℝ)
    (hH : ∀ v : E, H v v ≤ -μ * ‖v‖ ^ 2) (hK : ‖K - H‖ ≤ δ) (v : E) :
    K v v ≤ -(μ - δ) * ‖v‖ ^ 2 := by
  have hnorm : ‖(K - H) v v‖ ≤ δ * ‖v‖ ^ 2 := by
    calc
      ‖(K - H) v v‖ ≤ ‖(K - H) v‖ * ‖v‖ := ((K - H) v).le_opNorm v
      _ ≤ (‖K - H‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((K - H).le_opNorm v) (norm_nonneg _)
      _ ≤ δ * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hle := (le_abs_self ((K - H) v v)).trans hnorm
  simp only [sub_apply] at hle
  linarith [hH v]

variable {P : Type*} [TopologicalSpace P]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem norm_sub_neighborhood {B : Type*} [NormedAddCommGroup B]
    (G : P × E → B) {p : P} {a : E} (hG : ContinuousAt G (p, a))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set P, ∃ W : Set E, IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ a ∈ W ∧
      ∀ q ∈ U, ∀ x ∈ W, ‖G (q, x) - G (p, a)‖ < δ := by
  have hnear : {q | ‖G q - G (p, a)‖ < δ} ∈ 𝓝 (p, a) := by
    apply (hG.sub_const (G (p, a))).norm.eventually_lt continuousAt_const
    simpa only [sub_self, norm_zero] using hδ
  obtain ⟨U, W, hU, hp, hW, ha, hprod⟩ := mem_nhds_prod_iff'.mp hnear
  exact ⟨U, W, hU, hp, hW, ha, fun q hq x hx => hprod ⟨hq, hx⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem negative_hessian_neighborhood
    (f : P → E → ℝ) {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hH : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ Ω)) (m : ℝ) (hm : 0 < m)
    (hcoercive : ∀ v : E, (fderiv ℝ (fderiv ℝ (f p₀)) a) v v ≤ -m * ‖v‖ ^ 2) :
    ∃ U : Set P, ∃ W : Set E, IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ a ∈ W ∧
      ∀ p ∈ U, ∀ x ∈ W, ∀ v : E,
        (fderiv ℝ (fderiv ℝ (f p)) x) v v ≤ -(m / 2) * ‖v‖ ^ 2 := by
  let : NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance
  let H₀ := fderiv ℝ (fderiv ℝ (f p₀)) a
  have hHc : ContinuousAt (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (p₀, a) :=
    (hH (p₀, a) ⟨mem_univ _, ha⟩).continuousAt
      ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, ha⟩)
  obtain ⟨U, W, hU, hp, hW, haW, hprod⟩ := norm_sub_neighborhood
    (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2) hHc (half_pos hm)
  refine ⟨U, W, hU, hp, hW, haW, fun p hp x hx v => ?_⟩
  have hclose : ‖fderiv ℝ (fderiv ℝ (f p)) x - H₀‖ ≤ m / 2 := (hprod p hp x hx).le
  have h := quadratic_bound_of_norm_sub_le H₀
    (fderiv ℝ (fderiv ℝ (f p)) x) m (m / 2) hcoercive hclose v
  simpa only [show m - m / 2 = m / 2 by ring] using h

/-- A finite-dimensional scalar family with a strictly negative actual Hessian
at one critical point has a continuous branch of strict local maxima. One
parameter neighborhood and one spatial ball control uniqueness, Hessian
nondegeneracy, and a uniform quadratic deficit. No Hessian isomorphism is
supplied by the caller, and the parameter space is merely topological. -/
theorem exists_continuous_maximum_family
    (f : P → E → ℝ) {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hf : ∀ p, ContDiffOn ℝ 2 (f p) Ω)
    (hdf : ContinuousOn (fun q : P × E => fderiv ℝ (f q.1) q.2) (univ ×ˢ Ω))
    (hH : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ Ω))
    (hcrit : fderiv ℝ (f p₀) a = 0)
    (hneg : ∀ v : E, v ≠ 0 → (fderiv ℝ (fderiv ℝ (f p₀)) a) v v < 0) :
    ∃ r > 0, ∃ μ > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      closedBall a (2 * r) ⊆ Ω ∧ ∃ c : P → E,
        ContinuousOn c U ∧ c p₀ = a ∧
        (∀ p ∈ U, c p ∈ ball a (r / 2) ∧ fderiv ℝ (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r, fderiv ℝ (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          (fderiv ℝ (fderiv ℝ (f p)) x).IsInvertible ∧
          ∀ v : E, (fderiv ℝ (fderiv ℝ (f p)) x) v v ≤ -(2 * μ) * ‖v‖ ^ 2) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r,
          f p x ≤ f p (c p) - μ * ‖x - c p‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (f p) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), f p x < f p (c p)) := by
  let H₀ := fderiv ℝ (fderiv ℝ (f p₀)) a
  obtain ⟨m, hm, hcoercive⟩ := exists_coercivity_of_negative H₀ hneg
  obtain ⟨A, hA⟩ := exists_equiv_of_negative H₀ hneg
  obtain ⟨U₁, W, hU₁, hp₁, hW, haW, hboundNear⟩ :=
    negative_hessian_neighborhood f hΩ ha p₀ hH m hm hcoercive
  have hsub : (univ : Set P) ×ˢ (Ω ∩ W) ⊆ univ ×ˢ Ω :=
    fun _ hx => ⟨hx.1, hx.2.1⟩
  obtain ⟨r, hr, U₂, hU₂, hp₂, hball, c, hc, hc₀, hcspec, huniq, hinv, _⟩ :=
    exists_continuous_family f (hΩ.inter hW) ⟨ha, haW⟩ p₀
      (fun p => (hf p).mono inter_subset_left) (hdf.mono hsub) (hH.mono hsub) hcrit A hA
  have hrad : closedBall a r ⊆ closedBall a (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  have hcb (p : P) (hp : p ∈ U₂) : c p ∈ ball a r :=
    ball_subset_ball (by linarith) (hcspec p hp).1
  have hbound (p : P) (hp : p ∈ U₁ ∩ U₂) (x : E)
      (hx : x ∈ closedBall a (2 * r)) (v : E) :
      (fderiv ℝ (fderiv ℝ (f p)) x) v v ≤ -(m / 2) * ‖v‖ ^ 2 :=
    hboundNear p hp.1 x (hball hx).2 v
  have hdeficit (p : P) (hp : p ∈ U₁ ∩ U₂) (x : E) (hx : x ∈ closedBall a r) :
      f p x ≤ f p (c p) - (m / 4) * ‖x - c p‖ ^ 2 := by
    have h := quadratic_deficit_of_hessian_le (f p) (convex_closedBall a r)
      (fun y hy => (hf p).contDiffAt (hΩ.mem_nhds (hball (hrad hy)).1))
      (ball_subset_closedBall (hcb p hp.2)) hx (hcspec p hp.2).2 (m / 2)
      (fun y hy v => hbound p hp y (hrad hy) v)
    simpa only [show m / 2 / 2 = m / 4 by ring] using h
  refine ⟨r, hr, m / 4, by positivity, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩,
    fun x hx => (hball hx).1, c, hc.mono inter_subset_right, hc₀,
    fun p hp => hcspec p hp.2, fun p hp => huniq p hp.2, ?_, hdeficit, ?_⟩
  · intro p hp x hx
    refine ⟨hinv p hp.2 x hx, fun v => ?_⟩
    simpa only [show 2 * (m / 4) = m / 2 by ring] using hbound p hp x hx v
  · intro p hp
    have hballn : closedBall a r ∈ 𝓝 (c p) := closedBall_mem_nhds_of_mem (hcb p hp.2)
    constructor
    · filter_upwards [hballn] with x hx
      have h := hdeficit p hp x hx
      nlinarith [sq_nonneg ‖x - c p‖]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hballn,
        self_mem_nhdsWithin (a := c p) (s := {c p}ᶜ)] with x hx hne
      have hn : 0 < ‖x - c p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have h := hdeficit p hp x hx
      nlinarith

end FiniteDimension

end CriticalPoint
