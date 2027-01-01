/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothClosedSets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth limits on an exhaustion, slices of joint functions, and affine limits

Generic calculus used by the compactness arguments of the centred flat core.

* `exists_exhaustion_smooth_limits`: eventual jet bounds on compact convex sets `Q n` inside
  open sets `W n` give one subsequence along which every family member converges with all
  derivatives on every `Q n` (wrapper of `exists_common_smooth_closed_set_limits`);
* `iteratedFDeriv_prod_slice_eq`, `norm_iteratedFDeriv_prod_slice_le`,
  `fderiv_fderiv_prod_slice`, `derivWithin_Icc_prod_slice`: derivatives of the slices
  `x ↦ H (σ, x)` and `s ↦ H (s, x)` of a jointly smooth function `H` on `ℝ × V`;
* `eqOn_affine_of_iteratedFDerivWithin_two_eq_zero`: a smooth function on a convex set with
  vanishing second derivative is affine there;
* `eq_zero_of_tendsto_of_eventually_norm_le`: a limit of eventually arbitrarily small terms
  is zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

namespace RicciFlow.Analysis.Calculus

/-- A limit of terms that are eventually smaller than every positive `ε` is zero. -/
theorem eq_zero_of_tendsto_of_eventually_norm_le {Z : Type*} [NormedAddCommGroup Z]
    {g : ℕ → Z} {L : Z} (h : Tendsto g atTop (𝓝 L))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖g i‖ ≤ ε) : L = 0 := by
  have hle : ∀ ε : ℝ, 0 < ε → ‖L‖ ≤ ε := fun ε hε =>
    le_of_tendsto h.norm (hsmall ε hε)
  by_contra hne
  have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hne
  have := hle (‖L‖ / 2) (half_pos hpos)
  linarith

section Exhaustion
variable {ι V : Type*} [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **Smooth limits on an exhaustion.** Eventual smoothness on open sets `W n` and eventual
bounds on every derivative on compact convex regular closed sets `Q n ⊆ W n` give one strictly
increasing subsequence along which, for every family index `a` and every `n`, the functions
converge on `Q n` with all derivatives to a function smooth on `Q n`. -/
theorem exists_exhaustion_smooth_limits (W Q : ℕ → Set V) (hW : ∀ n, IsOpen (W n))
    (hQ : ∀ n, Convex ℝ (Q n)) (hQc : ∀ n, IsCompact (Q n))
    (hQi : ∀ n, (interior (Q n)).Nonempty) (hQr : ∀ n, closure (interior (Q n)) = Q n)
    (hQW : ∀ n, Q n ⊆ W n) (f : ι → ℕ → V → ℝ)
    (hf : ∀ a n, ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f a i) (W n))
    (hb : ∀ a n k, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q n, ‖iteratedFDeriv ℝ k (f a i) q‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (u : ι → ℕ → V → ℝ), StrictMono ψ ∧ ∀ a n,
      ContDiffOn ℝ ∞ (u a n) (Q n) ∧
      TendstoUniformlyOn (fun i => f a (ψ i)) (u a n) atTop (Q n) ∧
      ∀ k, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f a (ψ i)))
        (iteratedFDerivWithin ℝ k (u a n) (Q n)) atTop (Q n) := by
  obtain ⟨ψ, u, hψ, hu⟩ := Compactness.exists_common_smooth_closed_set_limits
    (ι := ι × ℕ) (fun p => W p.2) (fun p => Q p.2) (fun p => (hW p.2).uniqueDiffOn)
    (fun p => hQ p.2) (fun p => hQc p.2)
    (fun p => uniqueDiffOn_convex (hQ p.2) (hQi p.2)) (fun p => hQW p.2)
    (fun p => hQr p.2) (fun p => f p.1) (fun p => hf p.1 p.2) (fun p k => by
      obtain ⟨C, hC⟩ := hb p.1 p.2 k
      refine ⟨C.toNNReal, hC.mono fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_of_isOpen k (hW p.2) (hQW p.2 hq)]
      exact (hi q hq).trans (Real.le_coe_toNNReal C))
  refine ⟨ψ, fun a n => u (a, n), hψ, fun a n => ⟨(hu (a, n)).1, (hu (a, n)).2.1,
    fun k => ?_⟩⟩
  refine ((hu (a, n)).2.2 k).congr (Eventually.of_forall fun i q hq => ?_)
  exact iteratedFDerivWithin_of_isOpen k (hW n) (hQW n hq)

end Exhaustion

section Slice
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- The spatial slice `x ↦ H (σ, x)` of a function smooth on an open set has as `m`-th
derivative the joint `m`-th derivative restricted to the spatial directions. -/
theorem iteratedFDeriv_prod_slice_eq {S : Set (ℝ × V)} (hS : IsOpen S) {H : ℝ × V → Z}
    (hH : ContDiffOn ℝ ∞ H S) (σ : ℝ) (x : V) (hx : ((σ, x) : ℝ × V) ∈ S) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z => H (σ, z)) x =
      (iteratedFDeriv ℝ m H (σ, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ V) := by
  set c : ℝ × V := (σ, 0)
  set pr : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
  set H' : ℝ × V → Z := fun q => H (q + c)
  set S' : Set (ℝ × V) := (fun q => q + c) ⁻¹' S
  have hS' : IsOpen S' := hS.preimage (continuous_id.add continuous_const)
  have hH' : ContDiffOn ℝ ∞ H' S' :=
    hH.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => hq
  have hpc : ∀ z : V, pr z + c = (σ, z) := fun z => by
    simp [pr, c]
  have he : (fun z => H (σ, z)) = H' ∘ pr := by
    funext z
    simp only [Function.comp_apply, H', hpc]
  have hxS' : pr x ∈ S' := by
    change pr x + c ∈ S
    rw [hpc]
    exact hx
  have hW : IsOpen (pr ⁻¹' S') := hS'.preimage pr.continuous
  rw [he, ← iteratedFDerivWithin_of_isOpen m hW hxS',
    pr.iteratedFDerivWithin_comp_right hH' hS'.uniqueDiffOn hW.uniqueDiffOn hxS'
      (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen m hS' hxS']
  have hshift : iteratedFDeriv ℝ m H' (pr x) = iteratedFDeriv ℝ m H (σ, x) := by
    rw [← hpc x]
    exact iteratedFDeriv_comp_add_right m c (pr x)
  rw [hshift]

/-- The `m`-th derivative of the spatial slice is bounded by the joint `m`-th derivative. -/
theorem norm_iteratedFDeriv_prod_slice_le {S : Set (ℝ × V)} (hS : IsOpen S) {H : ℝ × V → Z}
    (hH : ContDiffOn ℝ ∞ H S) (σ : ℝ) (x : V) (hx : ((σ, x) : ℝ × V) ∈ S) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => H (σ, z)) x‖ ≤ ‖iteratedFDeriv ℝ m H (σ, x)‖ := by
  rw [iteratedFDeriv_prod_slice_eq hS hH σ x hx m]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine pow_le_one₀ (norm_nonneg _) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simp [Prod.norm_def]

/-- Second spatial derivatives of a slice are joint second derivatives in spatial directions. -/
theorem fderiv_fderiv_prod_slice {S : Set (ℝ × V)} (hS : IsOpen S) {w : ℝ → V → Z}
    (hH : ContDiffOn ℝ ∞ (fun q : ℝ × V => w q.1 q.2) S) (σ : ℝ) (x : V)
    (hx : ((σ, x) : ℝ × V) ∈ S) (v v' : V) :
    fderiv ℝ (fderiv ℝ (w σ)) x v v' =
      iteratedFDeriv ℝ 2 (fun q : ℝ × V => w q.1 q.2) (σ, x) ![(0, v), (0, v')] := by
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (w σ) x ![v, v']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2]
  have hslice := iteratedFDeriv_prod_slice_eq hS hH σ x hx 2
  change iteratedFDeriv ℝ 2 (fun z => w (σ, z).1 (σ, z).2) x ![v, v'] = _
  rw [hslice, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Time derivatives of a slice at a point of a closed interval, from joint differentiability. -/
theorem derivWithin_Icc_prod_slice {w : ℝ → V → Z} {a b t : ℝ} {x : V}
    (hG : DifferentiableAt ℝ (fun q : ℝ × V => w q.1 q.2) (t, x)) (hab : a < b)
    (ht : t ∈ Icc a b) :
    derivWithin (fun s => w s x) (Icc a b) t =
      fderiv ℝ (fun q : ℝ × V => w q.1 q.2) (t, x) (1, 0) := by
  have h : HasDerivAt (fun s => w s x) (fderiv ℝ (fun q : ℝ × V => w q.1 q.2) (t, x) (1, 0))
      t :=
    hG.hasFDerivAt.comp_hasDerivAt (x := t) (f := fun s : ℝ => ((s, x) : ℝ × V))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

end Slice

section Affine
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Affine limits.** A function smooth on a convex set of unique differentiability whose
second derivative within the set vanishes is affine on the set. -/
theorem eqOn_affine_of_iteratedFDerivWithin_two_eq_zero {Q : Set V} (hQ : Convex ℝ Q)
    (hQu : UniqueDiffOn ℝ Q) {u : V → ℝ} (hu : ContDiffOn ℝ ∞ u Q)
    (h2 : ∀ x ∈ Q, iteratedFDerivWithin ℝ 2 u Q x = 0) {x₀ : V} (hx₀ : x₀ ∈ Q) :
    ∀ x ∈ Q, u x = u x₀ + fderivWithin ℝ u Q x₀ (x - x₀) := by
  set L := fderivWithin ℝ u Q x₀
  have hd1 : ContDiffOn ℝ ∞ (fderivWithin ℝ u Q) Q :=
    hu.fderivWithin (m := ∞) hQu (by simp)
  have hconst : ∀ x ∈ Q, fderivWithin ℝ u Q x = L := by
    intro x hx
    refine hQ.is_const_of_fderivWithin_eq_zero (hd1.differentiableOn (by simp)) ?_ hx hx₀
    intro y hy
    ext v v'
    have h := iteratedFDerivWithin_two_apply u hQu hy ![v, v']
    rw [h2 y hy] at h
    simpa using h.symm
  have hdiff : DifferentiableOn ℝ u Q := hu.differentiableOn (by simp)
  have hg : ∀ x ∈ Q, HasFDerivWithinAt (fun y => u y - L (y - x₀)) (0 : V →L[ℝ] ℝ) Q x := by
    intro x hx
    have h1 : HasFDerivWithinAt u L Q x := by
      rw [← hconst x hx]
      exact (hdiff x hx).hasFDerivWithinAt
    have h2' : HasFDerivWithinAt (fun y => L (y - x₀)) L Q x := by
      have hfun : (fun y => L (y - x₀)) = fun y => L y - L x₀ :=
        funext fun y => map_sub L y x₀
      rw [hfun]
      exact (L.hasFDerivAt.sub_const (L x₀)).hasFDerivWithinAt
    have h3 := h1.sub h2'
    rwa [sub_self] at h3
  intro x hx
  have hc := hQ.is_const_of_fderivWithin_eq_zero (f := fun y => u y - L (y - x₀))
    (fun y hy => (hg y hy).differentiableWithinAt)
    (fun y hy => (hg y hy).fderivWithin (hQu y hy)) hx hx₀
  simp only [sub_self, map_zero, sub_zero] at hc
  linarith

end Affine

end RicciFlow.Analysis.Calculus
