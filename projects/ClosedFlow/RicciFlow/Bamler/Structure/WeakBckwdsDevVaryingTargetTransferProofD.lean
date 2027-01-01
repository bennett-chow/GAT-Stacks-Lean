/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetTransferProof

/-! # Child (D) of the varying-target transfer, over the operator jets of `Hⱼ - δ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The statement is `WeakBckwdsDevVaryingTargetDifferenceStatement`
(`WeakBckwdsDevVaryingTargetTransferProof.lean`).

Write `Gⱼ = Hⱼ - δ` as a field of bilinear forms. The difference of the coefficients is
`q = (z, u, v) ↦ Gⱼ(Aⱼ z)(DAⱼ(z) u)(DAⱼ(z) v)`. A local Faà di Bruno bound (`comp_bound`)
controls `Gⱼ ∘ Aⱼ ∘ fst`, local Leibniz bounds (`apply_bound`) the two applications, and
`pull_bound` combines them: the `r`-jet at `(z, u, v)`, `|u|, |v| ≤ 1`, is at most a constant
depending on `r` and the jet bound of `Aⱼ` times the `r`-jet bound of `Gⱼ` at `Aⱼ z`.

The remaining child `WeakBckwdsDevVaryingTargetOperatorJetStatement` passes from the
coefficient convergence `Hⱼ,ab → δₐ_b` to the operator jets of `Gⱼ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

namespace VttDiff

variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An open neighbourhood on which a map smooth at a point is smooth. -/
theorem exists_open {f : X → F} {x : X} {k : ℕ} (hf : ContDiffAt ℝ k f x) :
    ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ k f s := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := k) le_rfl (by simp)
  exact ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.2 hu,
    hfu.mono interior_subset⟩

/-- **Local Leibniz for an application.** -/
theorem apply_bound {f : X → F →L[ℝ] G} {g : X → F} {x : X} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) {a b : ℝ}
    (ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ a)
    (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ k (fun y => f y (g y)) x‖ ≤ 2 ^ k * a * b := by
  obtain ⟨u, hu, hxu, hfu⟩ := exists_open hf
  obtain ⟨v, hv, hxv, hgv⟩ := exists_open hg
  have hs : IsOpen (u ∩ v) := hu.inter hv
  have hx : x ∈ u ∩ v := ⟨hxu, hxv⟩
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have h := norm_iteratedFDerivWithin_clm_apply (hfu.mono inter_subset_left)
    (hgv.mono inter_subset_right) hs.uniqueDiffOn hx (n := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hs hx] at h
  refine h.trans ((Finset.sum_le_sum (g := fun i => (k.choose i : ℝ) * a * b)
    fun i hi => ?_).trans_eq ?_)
  · have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
    rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (k - i) hs hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') hch) (hb (k - i) (by omega))
      (norm_nonneg _) (mul_nonneg hch ha0)
  · rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose k

/-- **Local Faà di Bruno.** -/
theorem comp_bound {g : F → G} {f : X → F} {x : X} {k : ℕ} (hg : ContDiffAt ℝ k g (f x))
    (hf : ContDiffAt ℝ k f x) {c D : ℝ} (hc : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ c)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ k.factorial * c * D ^ k := by
  obtain ⟨t, ht, hxt, hgt⟩ := exists_open hg
  obtain ⟨s0, hs0, hxs0, hfs0⟩ := exists_open hf
  have hs : IsOpen (s0 ∩ f ⁻¹' t) := hfs0.continuousOn.isOpen_inter_preimage hs0 ht
  have hxs : x ∈ s0 ∩ f ⁻¹' t := ⟨hxs0, hxt⟩
  have h := norm_iteratedFDerivWithin_comp_le hgt (hfs0.mono inter_subset_left) le_rfl
    ht.uniqueDiffOn hs.uniqueDiffOn (fun y hy => hy.2) hxs (C := c) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ht hxt]; exact hc i hi)
    (fun i hi1 hi2 => by rw [iteratedFDerivWithin_of_isOpen i hs hxs]; exact hD i hi1 hi2)
  rwa [iteratedFDerivWithin_of_isOpen k hs hxs] at h

/-- **Precomposition with a linear map of norm `≤ 1`.** -/
theorem right_comp_bound (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) {f : Y → F} {x : X} {k : ℕ}
    (hf : ContDiffAt ℝ k f (L x)) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  obtain ⟨s, hs, hxs, hfs⟩ := exists_open hf
  have hpre : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hxs' : x ∈ L ⁻¹' s := hxs
  have h := L.iteratedFDerivWithin_comp_right hfs hs.uniqueDiffOn hpre.uniqueDiffOn hxs
    (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hpre hxs', iteratedFDerivWithin_of_isOpen k hs hxs]
    at h
  rw [h]
  calc ‖(iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hL
    _ = ‖iteratedFDeriv ℝ k f (L x)‖ := mul_one _

/-- **The jets of a linear map.** -/
theorem lin_bound (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) {x : X} (hx : ‖L x‖ ≤ 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ 1 := by
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact hx
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hd : fderiv ℝ (⇑L) = fun _ => L := funext fun y => L.fderiv
    rw [hd]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]; exact hL
    | succ i => rw [iteratedFDeriv_const_of_ne (by omega)]; simp

/-- The constant of `pull_bound`. -/
def pullConst (r : ℕ) (C : ℝ) : ℝ :=
  2 ^ r * (2 ^ r * ((r.factorial : ℝ) * max C 1 ^ r) * (2 ^ r * max C 1)) *
    (2 ^ r * max C 1)

theorem pullConst_nonneg (r : ℕ) (C : ℝ) : 0 ≤ pullConst r C := by
  have h1 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  unfold pullConst
  positivity

/-- **The pulled back field of bilinear forms.** If the jets of `A` of orders `1, …, r + 1`
at `z` are at most `C` and those of `G` of orders `≤ r` at `A z` at most `ε`, then the
`r`-jet of `(z, u, v) ↦ G(A z)(DA(z) u)(DA(z) v)` at `|u|, |v| ≤ 1` is at most
`pullConst r C * ε`. -/
theorem pull_bound {A : X → X} {G : X → X →L[ℝ] X →L[ℝ] ℝ} {z u v : X}
    (hA : ContDiffAt ℝ ∞ A z) (hG : ContDiffAt ℝ ∞ G (A z)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (r : ℕ) {C ε : ℝ}
    (hAC : ∀ i, 1 ≤ i → i ≤ r + 1 → ‖iteratedFDeriv ℝ i A z‖ ≤ C)
    (hGε : ∀ i ≤ r, ‖iteratedFDeriv ℝ i G (A z)‖ ≤ ε) :
    ‖iteratedFDeriv ℝ r (fun q : X × X × X => G (A q.1) (fderiv ℝ A q.1 q.2.1)
      (fderiv ℝ A q.1 q.2.2)) (z, u, v)‖ ≤ pullConst r C * ε := by
  set D := max C 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  have hCD : C ≤ D := le_max_left _ _
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hGε 0 (Nat.zero_le _))
  have hinf : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ ∞ := WbdHigherDeriv.nat_le_infty
  have hc : ∀ i ≤ r, (i : WithTop ℕ∞) ≤ r := fun i hi => by exact_mod_cast hi
  set q : X × X × X := (z, u, v)
  -- the pieces
  let L1 : X × X × X →L[ℝ] X := ContinuousLinearMap.fst ℝ X (X × X)
  let L2 : X × X × X →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X X).comp (ContinuousLinearMap.snd ℝ X (X × X))
  let L3 : X × X × X →L[ℝ] X :=
    (ContinuousLinearMap.snd ℝ X X).comp (ContinuousLinearMap.snd ℝ X (X × X))
  have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hL2 : ‖L2‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_fst_le ..) (ContinuousLinearMap.norm_snd_le ..)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hL3 : ‖L3‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_snd_le ..) (ContinuousLinearMap.norm_snd_le ..)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hAr : ContDiffAt ℝ r A z := hA.of_le (hinf r)
  have hGr : ContDiffAt ℝ r G (A z) := hG.of_le (hinf r)
  have hdA : ContDiffAt ℝ r (fderiv ℝ A) z :=
    hA.fderiv_right (by exact_mod_cast hinf (r + 1))
  -- `Φ = G ∘ A ∘ fst`
  have hAL : ContDiffAt ℝ r (A ∘ L1) q := hAr.comp q L1.contDiff.contDiffAt
  have hΦ : ContDiffAt ℝ r (G ∘ (A ∘ L1)) q := hGr.comp q hAL
  have hΦb : ∀ i ≤ r, ‖iteratedFDeriv ℝ i (G ∘ (A ∘ L1)) q‖ ≤
      (r.factorial : ℝ) * ε * D ^ r := by
    intro i hi
    have h := comp_bound (g := G) (f := A ∘ L1) (x := q) (hGr.of_le (hc i hi))
      (hAL.of_le (hc i hi))
      (c := ε) (D := D) (fun l hl => hGε l (hl.trans hi)) (fun l hl1 hl2 => by
        refine (right_comp_bound L1 hL1 (x := q) (f := A) (hA.of_le (hinf l))).trans ?_
        refine (hAC l hl1 (by omega)).trans (hCD.trans ?_)
        exact le_self_pow₀ hD1 (by omega))
    refine h.trans ?_
    have hf : (i.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hi
    have hp : D ^ i ≤ D ^ r := pow_le_pow_right₀ hD1 hi
    have h0 : (0 : ℝ) ≤ i.factorial := Nat.cast_nonneg _
    calc (i.factorial : ℝ) * ε * D ^ i ≤ r.factorial * ε * D ^ i := by gcongr
      _ ≤ r.factorial * ε * D ^ r := by gcongr
  -- `X = DA ∘ fst` applied to `L2` (and `L3`)
  have hdAL : ContDiffAt ℝ r (fderiv ℝ A ∘ L1) q := hdA.comp q L1.contDiff.contDiffAt
  have hdALb : ∀ i ≤ r, ‖iteratedFDeriv ℝ i (fderiv ℝ A ∘ L1) q‖ ≤ D := by
    intro i hi
    refine (right_comp_bound L1 hL1 (x := q) (f := fderiv ℝ A) (hdA.of_le (hc i hi))).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (hAC (i + 1) (by omega) (by omega)).trans hCD
  have happ : ∀ (L : X × X × X →L[ℝ] X), ‖L‖ ≤ 1 → ‖L q‖ ≤ 1 → ∀ i ≤ r,
      ‖iteratedFDeriv ℝ i (fun y => (fderiv ℝ A ∘ L1) y (L y)) q‖ ≤ 2 ^ r * D := by
    intro L hL hLq i hi
    have h := apply_bound (hdAL.of_le (hc i hi)) L.contDiff.contDiffAt
      (fun l hl => hdALb l (hl.trans hi)) (fun l _ => lin_bound L hL hLq l)
    refine h.trans ?_
    have hp : (2 : ℝ) ^ i ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hi
    have hD0 : 0 ≤ D := zero_le_one.trans hD1
    nlinarith
  have hX := happ L2 hL2 hu
  have hY := happ L3 hL3 hv
  have hXc : ContDiffAt ℝ r (fun y => (fderiv ℝ A ∘ L1) y (L2 y)) q :=
    hdAL.clm_apply L2.contDiff.contDiffAt
  have hYc : ContDiffAt ℝ r (fun y => (fderiv ℝ A ∘ L1) y (L3 y)) q :=
    hdAL.clm_apply L3.contDiff.contDiffAt
  -- `P = Φ X`
  have hPc : ContDiffAt ℝ r (fun y => (G ∘ (A ∘ L1)) y ((fderiv ℝ A ∘ L1) y (L2 y))) q :=
    hΦ.clm_apply hXc
  have hP : ∀ i ≤ r, ‖iteratedFDeriv ℝ i
      (fun y => (G ∘ (A ∘ L1)) y ((fderiv ℝ A ∘ L1) y (L2 y))) q‖ ≤
      2 ^ r * ((r.factorial : ℝ) * ε * D ^ r) * (2 ^ r * D) := by
    intro i hi
    have h := apply_bound (hΦ.of_le (hc i hi)) (hXc.of_le (hc i hi))
      (fun l hl => hΦb l (hl.trans hi)) (fun l hl => hX l (hl.trans hi))
    refine h.trans ?_
    have hp : (2 : ℝ) ^ i ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hi
    have h1 : 0 ≤ (r.factorial : ℝ) * ε * D ^ r := by positivity
    have h2 : 0 ≤ 2 ^ r * D := by positivity
    gcongr
  have h := apply_bound hPc hYc hP hY
  have hfun : (fun q : X × X × X => G (A q.1) (fderiv ℝ A q.1 q.2.1)
      (fderiv ℝ A q.1 q.2.2)) = fun y =>
      ((G ∘ (A ∘ L1)) y ((fderiv ℝ A ∘ L1) y (L2 y))) ((fderiv ℝ A ∘ L1) y (L3 y)) := rfl
  rw [hfun]
  refine h.trans (le_of_eq ?_)
  simp only [pullConst, ← hDdef]
  ring

end VttDiff

/-- The Euclidean metric as a field value. -/
def vttDelta (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ

theorem vttDelta_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    vttDelta n x y = inner ℝ x y :=
  innerSL_apply_apply ℝ x y

/-- **Child (D0): operator jets of `Hⱼ - δ`** (Euclidean). If `Hⱼ` is eventually smooth on
`B(0, ρ + 1)` and its coefficients converge to `δ` in every `C^m` on `B̄(0, ρ + 1)`, then
every jet of the field of bilinear forms `Hⱼ - δ` tends to `0` uniformly on `B̄(0, ρ)`.

*Why true.* `Hⱼ(y) - δ = Σₐ_b (Hⱼ,ab(y) - δₐ_b) eₐ* ⊗ e_b*`, a finite sum of smooth scalar
functions times constant forms of norm `≤ 1`; the jets of each summand are those of the
coefficient, and `B̄(0, ρ) ⊆ B(0, ρ + 1)` is open-interior so the jets are those of smooth
maps. -/
def WeakBckwdsDevVaryingTargetOperatorJetStatement : Prop :=
  ∀ (n : ℕ) (H : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ρ : ℝ),
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) (Metric.ball 0 (ρ + 1))) →
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 (ρ + 1),
      ∀ a b : Fin n, ‖iteratedFDeriv ℝ m (fun z => H j z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) - if a = b then 1 else 0) y‖ ≤ ε) →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ m (fun z => H j z -
        vttDelta n) y‖
        ≤ ε

/-- Uniform jet bounds of all orders `1, …, N` from bounds of each order. -/
theorem weakBckwdsDevVaryingTarget_uniform_jets {n : ℕ}
    {A : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hjet : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (A j) z‖ ≤ C) (N : ℕ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ∀ i, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i (A j) z‖ ≤ C := by
  induction N with
  | zero => exact ⟨0, Eventually.of_forall fun _ _ _ i h1 h2 => (by omega : False).elim⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hjet (N + 1) (by omega)
    refine ⟨max C C', ?_⟩
    filter_upwards [hC, hC'] with j hj hj' z hz i hi1 hi2
    rcases Nat.lt_or_ge i (N + 1) with hlt | hge
    · exact (hj z hz i hi1 (by omega)).trans (le_max_left _ _)
    · obtain rfl : i = N + 1 := by omega
      exact (hj' z hz).trans (le_max_right _ _)

/-- **(D) over (D0).** -/
theorem weakBckwdsDevVaryingTargetDifference_of_operatorJet
    (hD0 : WeakBckwdsDevVaryingTargetOperatorJetStatement) :
    WeakBckwdsDevVaryingTargetDifferenceStatement := by
  intro n A H K W ρ hK hW hKW hA hmap hH hHδ hjet p ε hε
  obtain ⟨C, hC⟩ := weakBckwdsDevVaryingTarget_uniform_jets hjet (p + 1)
  set K0 : ℝ := ∑ r ∈ Finset.range (p + 1), VttDiff.pullConst r C with hK0
  have hK0n : 0 ≤ K0 := Finset.sum_nonneg fun r _ => VttDiff.pullConst_nonneg r C
  have hεG : 0 < ε / (K0 + 1) := div_pos hε (by linarith)
  have hG : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (p + 1), ∀ y ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ i (fun z => H j z -
        vttDelta n) y‖
        ≤ ε / (K0 + 1) :=
    (eventually_all_finset _).2 fun i _ => hD0 n H ρ hH hHδ i _ hεG
  filter_upwards [hC, hG, hA, hmap, hH] with j hCj hGj hAj hmj hHj
  rintro r hr ⟨z, u, v⟩ ⟨hz, hu, hv⟩
  have hzW : z ∈ W := hKW hz
  have hAz : ContDiffAt ℝ ∞ (A j) z := hAj.contDiffAt (hW.mem_nhds hzW)
  have hAzρ := hmj hzW
  have hGz : ContDiffAt ℝ ∞ (fun y => H j y -
      vttDelta n)
      (A j z) := by
    refine (hHj.contDiffAt (Metric.isOpen_ball.mem_nhds ?_)).sub contDiffAt_const
    have h0 := mem_closedBall_zero_iff.1 hAzρ
    exact mem_ball_zero_iff.2 (by linarith)
  have hb := VttDiff.pull_bound hAz hGz (mem_closedBall_zero_iff.1 hu)
    (mem_closedBall_zero_iff.1 hv) r (C := C) (ε := ε / (K0 + 1))
    (fun i hi1 hi2 => hCj z hz i hi1 (by omega))
    (fun i hi => hGj i (Finset.mem_range.2 (by omega)) _ hAzρ)
  have hfun : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1)
        (fderiv ℝ (A j) q.1 q.2.2) - weakBckwdsDevEuclidPullbackCoord (A j) q) =
      fun q => (H j (A j q.1) -
        vttDelta n)
        (fderiv ℝ (A j) q.1 q.2.1) (fderiv ℝ (A j) q.1 q.2.2) := by
    funext q
    simp [weakBckwdsDevEuclidPullbackCoord, vttDelta_apply]
  rw [hfun]
  refine hb.trans ?_
  have hle : VttDiff.pullConst r C ≤ K0 :=
    Finset.single_le_sum (fun r _ => VttDiff.pullConst_nonneg r C)
      (Finset.mem_range.2 (by omega))
  calc VttDiff.pullConst r C * (ε / (K0 + 1)) ≤ K0 * (ε / (K0 + 1)) := by
        gcongr
    _ ≤ (K0 + 1) * (ε / (K0 + 1)) := by gcongr; linarith
    _ = ε := by field_simp

end RicciFlow.Bamler.Structure
