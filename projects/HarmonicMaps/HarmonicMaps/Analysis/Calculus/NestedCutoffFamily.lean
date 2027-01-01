/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffPartitionBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Calculus.MeanValue

/-! # Shared nested-cutoff derivatives and local fixed-scale budgets

Source: Chow--Jiang--Naber, working revision V200, Chapter6,
c:reifenberg:intrinsic_nested_cutoffs and c:reifenberg:intrinsic_nested_scale_local.
The same nested physical family and finite partition are retained. Query radius,
graph scale and active physical scale remain distinct.
-/

open Set
open scoped NNReal ContDiff
noncomputable section
variable {X ι : Type*}

/-- The actual finite partition indexed by its background (`none`) and its
level/cover-center pairs (`some`). -/
def nestedCutoffPartition (s : ℕ → Finset ι) (φ : ℕ → ι → X → ℝ)
    (S : ℕ → X → ℝ) (n : ℕ) : (Option (Σ β : Fin (n + 1), ↥(s β))) → X → ℝ
  | none => fun x => 1 - S 0 x
  | some i => nestedCutoffPiece φ S n i.1 i.2

/-- Summing the full family agrees with the background plus the original
double sum, including for nonlinear functions of the individual weights. -/
theorem sum_nestedCutoffPartition_comp {F : Type*} [AddCommMonoid F]
    (s : ℕ → Finset ι) (φ : ℕ → ι → X → ℝ) (S : ℕ → X → ℝ) (n : ℕ)
    (f : (X → ℝ) → F) :
    (∑ i, f (nestedCutoffPartition s φ S n i)) =
      f (fun x => 1 - S 0 x) +
        ∑ β : Fin (n + 1), ∑ a ∈ s β, f (nestedCutoffPiece φ S n β a) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [nestedCutoffPartition]
  congr 1
  apply Finset.sum_congr rfl
  intro β _hβ
  exact Finset.sum_coe_sort (s β) (fun a => f (nestedCutoffPiece φ S n β a))

theorem nestedCutoffPartition_nonneg
    {s : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ} {S : ℕ → X → ℝ}
    (hφ : ∀ β, ∀ a ∈ s β, ∀ x, 0 ≤ φ β a x)
    (hS : ∀ β x, S β x ≤ 1) (n : ℕ) (i : Option (Σ β : Fin (n + 1), ↥(s β)))
    (x : X) : 0 ≤ nestedCutoffPartition s φ S n i x := by
  cases i with
  | none => exact sub_nonneg.mpr (hS 0 x)
  | some i => exact nestedCutoffPiece_nonneg (hφ i.1 i.2 i.2.property x) (hS _ x)

/-- The full finite family is a partition of unity everywhere. -/
theorem sum_nestedCutoffPartition_eq_one
    {s : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ} {S : ℕ → X → ℝ}
    (hsum : ∀ β x, (∑ a ∈ s β, φ β a x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, 0 < S (β + 1) x → S β x = 1) (n : ℕ) (x : X) :
    ∑ i, nestedCutoffPartition s φ S n i x = 1 := by
  rw [sum_nestedCutoffPartition_comp s φ S n (fun f => f x)]
  exact sum_nestedCutoffPartition hsum hS hnest n x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_nestedCutoffPartition
    {s : ℕ → Finset ι} {φ : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ} {k : ℕ∞}
    (hφ : ∀ β, ∀ a ∈ s β, ContDiff ℝ k (φ β a))
    (hS : ∀ β, ContDiff ℝ k (S β)) (n : ℕ)
    (i : Option (Σ β : Fin (n + 1), ↥(s β))) :
    ContDiff ℝ k (nestedCutoffPartition s φ S n i) := by
  cases i with
  | none => exact contDiff_const.sub (hS 0)
  | some i => exact contDiff_nestedCutoffPiece (hφ i.1 i.2 i.2.property) (hS _)

/-- The aggregate estimates retain their constants when expressed as one
finite family, ready for the projection interpolation API. -/
theorem sum_norm_fderiv_nestedCutoffPartition_at_scale_full
    {s : ℕ → Finset ι} {φ : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ}
    (hφ : ∀ β, ∀ a ∈ s β, ContDiff ℝ 2 (φ β a))
    (hφn : ∀ β, ∀ a ∈ s β, ∀ x, 0 ≤ φ β a x)
    (hsum : ∀ β x, (∑ a ∈ s β, φ β a x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[nhds x] (fun _ => 1))
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q κ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hκ : 0 < κ) (hstep : ∀ β, r (β + 1) = q * r β) {M₁ M₂ : ℝ≥0}
    (hbudget : ∀ β x, r β * (∑ a ∈ s β, ‖fderiv ℝ (φ β a) x‖) ≤ (M₁ : ℝ) ∧
      (r β) ^ 2 * (∑ a ∈ s β, ‖fderiv ℝ (fderiv ℝ (φ β a)) x‖) ≤ (M₂ : ℝ))
    (n : ℕ) (x : E) :
    let R := nestedCutoffScale (fun β => κ / q * r β) S n x
    R * (∑ i, ‖fderiv ℝ (nestedCutoffPartition s φ S n i) x‖) ≤
      2 * (κ / q) * (1 + q⁻¹) * (M₁ : ℝ) ∧
    R ^ 2 * (∑ i, ‖fderiv ℝ (fderiv ℝ (nestedCutoffPartition s φ S n i)) x‖) ≤
      2 * (κ / q) ^ 2 * ((1 + q⁻¹ ^ 2) * (M₂ : ℝ) + 2 * q⁻¹ * (M₁ : ℝ) ^ 2) := by
  dsimp only
  rw [sum_nestedCutoffPartition_comp s φ S n (fun f => ‖fderiv ℝ f x‖),
    sum_nestedCutoffPartition_comp s φ S n (fun f => ‖fderiv ℝ (fderiv ℝ f) x‖)]
  exact sum_norm_fderiv_nestedCutoffPartition_at_scale hφ hφn hsum hS hnest hr hq hq₁ hκ
    hstep hbudget n x

end

noncomputable section

open Set Filter ContinuousLinearMap
open scoped NNReal Topology BigOperators

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem nestedCutoffPiece_first_scaled_le
    {s : ℕ → Finset ι} {f : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ} {x : E}
    (hf : ∀ β, ∀ i ∈ s β, DifferentiableAt ℝ (f β i) x)
    (hfn : ∀ β, ∀ i ∈ s β, 0 ≤ f β i x)
    (hsum : ∀ β y, (∑ i ∈ s β, f β i y) = S β y)
    (hS : ∀ β, S β x ∈ Icc (0 : ℝ) 1)
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q : ℝ} (hq : 0 < q)
    (hstep : ∀ β, r (β + 1) = q * r β) {M : ℝ≥0}
    (hbudget : ∀ β, r β * (∑ i ∈ s β, ‖fderiv ℝ (f β i) x‖) ≤ (M : ℝ))
    (n β : ℕ) :
    r β * (∑ i ∈ s β, ‖fderiv ℝ (nestedCutoffPiece f S n β i) x‖) ≤
      (1 + q⁻¹) * (M : ℝ) := by
  by_cases hbn : β < n
  · have heq : S (β + 1) = fun y => ∑ i ∈ s (β + 1), f (β + 1) i y :=
      funext fun y => (hsum (β + 1) y).symm
    have hchild : DifferentiableAt ℝ (S (β + 1)) x := by
      rw [heq]
      exact DifferentiableAt.fun_sum (hf (β + 1))
    have hD : ‖fderiv ℝ (S (β + 1)) x‖ ≤
        ∑ i ∈ s (β + 1), ‖fderiv ℝ (f (β + 1) i) x‖ := by
      rw [heq, fderiv_fun_sum (hf (β + 1))]
      exact norm_sum_le _ _
    have hchildBudget : (q * r β) * ‖fderiv ℝ (S (β + 1)) x‖ ≤ (M : ℝ) := by
      rw [← hstep]
      exact (mul_le_mul_of_nonneg_left hD (hr _).le).trans (hbudget _)
    have hchildScaled : r β * ‖fderiv ℝ (S (β + 1)) x‖ ≤ q⁻¹ * (M : ℝ) := by
      apply (le_inv_mul_iff₀ hq).mpr
      nlinarith [hchildBudget]
    have hfs : (∑ i ∈ s β, f β i x) ≤ 1 := by
      rw [hsum]
      exact (hS β).2
    have hsplit := sum_norm_fderiv_one_sub_mul_le (s β) (f β) (hf β) hchild
      (hfn β) hfs (hS (β + 1))
    have hpiece (i : ι) : nestedCutoffPiece f S n β i =
        fun y => (1 - S (β + 1) y) * f β i y := by
      funext y
      exact ite_eq_left hbn
    simp only [hpiece]
    have hscaled := mul_le_mul_of_nonneg_left hsplit (hr β).le
    nlinarith [hbudget β]
  · have hpiece (i : ι) : nestedCutoffPiece f S n β i = f β i := by
      funext y
      exact ite_eq_right hbn
    simp only [hpiece]
    apply (hbudget β).trans
    nlinarith [mul_nonneg (inv_nonneg.mpr hq.le) M.coe_nonneg]

/-- The literal physical nested partition has a first-derivative aggregate
budget in any pointwise continuous pullback. The radii and derivative inputs
are per-level budgets at the same query. Closed physical supports, not a
global regularity assumption on the pullback map, prevent accumulation. -/
theorem sum_norm_fderiv_nestedCutoffPartition_comp_at_scale_le
    {X : Type*} [TopologicalSpace X]
    {s : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ} {S : ℕ → X → ℝ}
    (hφn : ∀ β, ∀ i ∈ s β, ∀ y, 0 ≤ φ β i y)
    (hsum : ∀ β y, (∑ i ∈ s β, φ β i y) = S β y)
    (hS : ∀ β y, S β y ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ β, Continuous (S β))
    (hnest : ∀ β y, y ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 y] (fun _ => 1))
    (F : E → X) {x : E} (hF : ContinuousAt F x)
    (hφ : ∀ β, ∀ i ∈ s β, DifferentiableAt ℝ (fun y => φ β i (F y)) x)
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q κ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hκ : 0 < κ) (hstep : ∀ β, r (β + 1) = q * r β) {M : ℝ≥0}
    (hbudget : ∀ β,
      r β * (∑ i ∈ s β, ‖fderiv ℝ (fun y => φ β i (F y)) x‖) ≤ (M : ℝ))
    (n : ℕ) :
    let R := nestedCutoffScale (fun β => κ / q * r β) S n (F x)
    R * (∑ i, ‖fderiv ℝ (fun y => nestedCutoffPartition s φ S n i (F y)) x‖) ≤
      2 * (κ / q) * (1 + q⁻¹) * (M : ℝ) := by
  classical
  let c : ℕ → ℝ := fun β => κ / q * r β
  let R := nestedCutoffScale c S n (F x)
  let K := κ / q
  let B := (1 + q⁻¹) * (M : ℝ)
  let f : ℕ → ι → E → ℝ := fun β i y => φ β i (F y)
  let U : ℕ → E → ℝ := fun β y => S β (F y)
  let D : Fin (n + 2) → ℝ :=
    Fin.cases (‖fderiv ℝ (fun y => 1 - S 0 (F y)) x‖)
      (fun β => ∑ i ∈ s β,
        ‖fderiv ℝ (fun y => nestedCutoffPiece φ S n β i (F y)) x‖)
  change R * (∑ i,
    ‖fderiv ℝ (fun y => nestedCutoffPartition s φ S n i (F y)) x‖) ≤
      2 * K * (1 + q⁻¹) * (M : ℝ)
  have hK : 0 ≤ K := (div_pos hκ hq).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcpos (β : ℕ) : 0 < c β := mul_pos (div_pos hκ hq) (hr β)
  have hcstep (β : ℕ) : c (β + 1) = q * c β := by
    dsimp [c]
    rw [hstep]
    ring
  have hc : Antitone c := by
    apply antitone_nat_of_succ_le
    intro β
    rw [hcstep]
    exact mul_le_of_le_one_left (hcpos β).le hq₁
  have hRbounds := nestedCutoffScale_mem_Icc (fun β => hS β (F x))
    (antitone_of_nested_cutoffs hS hnest (F x)) c n
    (fun β _ => (⟨(hcpos β).le, hc (Nat.zero_le β)⟩ : c β ∈ Icc 0 (c 0)))
  have hscale (i : Fin (n + 2))
      (hi : F x ∈ tsupport (nestedCutoffWeight S n i)) :
      R ≤ K * Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i := by
    revert hi
    refine Fin.cases (fun _ => hRbounds.2) (fun β hi => ?_) i
    have hb := (nestedCutoffScale_mem_Icc_on_tsupport
      hcont hS hnest hc hq hcstep n β.succ hi).2
    have heq : c β.succ / q = K * r β := by
      change (κ / q * r ((β : ℕ) + 1)) / q = _
      rw [hstep]
      dsimp [K]
      field_simp [hq.ne']
    simpa only [heq, Fin.cases_succ] using hb
  have hp (β : ℕ) (y : X) (hy : 0 < S (β + 1) y) : S β y = 1 :=
    (hnest β y (subset_tsupport _ hy.ne')).eq_of_nhds
  have hz (i : Fin (n + 2))
      (hi : F x ∉ tsupport (nestedCutoffWeight S n i)) : D i = 0 := by
    revert hi
    refine Fin.cases ?_ (fun β => ?_) i
    · intro hi
      have hzero := hF.eventually (notMem_tsupport_iff_eventuallyEq.mp hi)
      change (fun y : E => 1 - S 0 (F y)) =ᶠ[𝓝 x] (fun _ => 0) at hzero
      change ‖fderiv ℝ (fun y => 1 - S 0 (F y)) x‖ = 0
      rw [hzero.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]
    · intro hi
      change (∑ i ∈ s β,
        ‖fderiv ℝ (fun y => nestedCutoffPiece φ S n β i (F y)) x‖) = 0
      apply Finset.sum_eq_zero
      intro a ha
      have hnot : F x ∉ tsupport (nestedCutoffPiece φ S n β a) :=
        fun hx => hi (tsupport_nestedCutoffPiece_subset hφn hsum hS hp n β ha hx)
      have hzero := hF.eventually (notMem_tsupport_iff_eventuallyEq.mp hnot)
      change (fun y : E => nestedCutoffPiece φ S n β a (F y)) =ᶠ[𝓝 x]
        (fun _ => (0 : ℝ)) at hzero
      rw [hzero.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]
  have hlocal (i : Fin (n + 2)) :
      Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i * D i ≤ B := by
    refine Fin.cases ?_ (fun β => ?_) i
    · have heq : (fun y => S 0 (F y)) = fun y => ∑ i ∈ s 0, φ 0 i (F y) :=
        funext fun y => (hsum 0 (F y)).symm
      have hD : ‖fderiv ℝ (fun y => S 0 (F y)) x‖ ≤
          ∑ i ∈ s 0, ‖fderiv ℝ (fun y => φ 0 i (F y)) x‖ := by
        rw [heq, fderiv_fun_sum (hφ 0)]
        exact norm_sum_le _ _
      change r 0 * ‖fderiv ℝ (fun y => 1 - S 0 (F y)) x‖ ≤ B
      rw [fderiv_const_sub, norm_neg]
      apply ((mul_le_mul_of_nonneg_left hD (hr 0).le).trans (hbudget 0)).trans
      dsimp only [B]
      nlinarith [mul_nonneg (inv_nonneg.mpr hq.le) M.coe_nonneg]
    · have hb := nestedCutoffPiece_first_scaled_le
        (s := s) (f := f) (S := U) (x := x) hφ
        (fun β i hi => hφn β i hi (F x))
        (fun β y => hsum β (F y)) (fun β => hS β (F x))
        hr hq hstep hbudget n β
      change r β * (∑ i ∈ s β,
        ‖fderiv ℝ (fun y => nestedCutoffPiece φ S n β i (F y)) x‖) ≤ B
      exact hb
  have hDnonneg (i : Fin (n + 2)) : 0 ≤ D i := by
    refine Fin.cases (norm_nonneg _) (fun β => ?_) i
    exact Finset.sum_nonneg fun a _ => norm_nonneg _
  have hb (i : Fin (n + 2)) (hi : F x ∈ tsupport (nestedCutoffWeight S n i)) :
      R * D i ≤ K * B := by
    calc
      _ ≤ (K * Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i) * D i :=
        mul_le_mul_of_nonneg_right (hscale i hi) (hDnonneg i)
      _ = K * (Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i * D i) := by ring
      _ ≤ K * B := mul_le_mul_of_nonneg_left (hlocal i) hK
  let active := Finset.univ.filter
    (fun i : Fin (n + 2) => F x ∈ tsupport (nestedCutoffWeight S n i))
  have hcard : active.card ≤ 2 := by
    have heq : (active : Set (Fin (n + 2))) =
        {i | F x ∈ tsupport (nestedCutoffWeight S n i)} := by
      ext i
      simp [active]
    rw [← Set.ncard_coe_finset, heq]
    exact ncard_nestedCutoffWeight_tsupport_le_two hS hnest n (F x)
  have hsumActive : (∑ i, R * D i) = ∑ i ∈ active, R * D i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ active)
    intro i _hi hnot
    rw [hz i (by simpa [active] using hnot), mul_zero]
  have haggregate : (∑ i, R * D i) ≤ 2 * K * B := by
    rw [hsumActive]
    calc
      _ ≤ ∑ _i ∈ active, K * B :=
        Finset.sum_le_sum fun i hi => hb i (by simpa [active] using hi)
      _ = (active.card : ℝ) * (K * B) := by simp
      _ ≤ 2 * (K * B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hK hB)
      _ = 2 * K * B := by ring
  rw [← Finset.mul_sum, Fin.sum_univ_succ] at haggregate
  rw [sum_nestedCutoffPartition_comp s φ S n
    (fun f => ‖fderiv ℝ (fun y => f (F y)) x‖)]
  change R * (D 0 + ∑ i : Fin (n + 1), D i.succ) ≤
    2 * K * (1 + q⁻¹) * (M : ℝ)
  convert haggregate using 1
  dsimp only [B]
  ring


section FixedScale
open Filter ContinuousLinearMap
open scoped Topology BigOperators
variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

/-- Convert the derivative budget of the same literal physical nested
partition to one fixed graph scale on a convex coordinate patch. The query
patch lies in the closed `t`-ball at its anchor, and the displayed scale-buffer
inequality is required. No conclusion about the whole physical `s`-ball or
smallness of a graph-transform constant is implicit. -/
theorem nestedCutoffPartition_comp_fixed_scale_budget_on_convex
    {ι : Type*} {J : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ} {S : ℕ → X → ℝ}
    (hφn : ∀ β, ∀ i ∈ J β, ∀ y, 0 ≤ φ β i y)
    (hsum : ∀ β y, (∑ i ∈ J β, φ β i y) = S β y)
    (hS : ∀ β y, S β y ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ β, Continuous (S β))
    (hnest : ∀ β y, y ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 y] (fun _ => 1))
    (F : E → X) {U : Set E} (hU : Convex ℝ U)
    (hF : ∀ z ∈ U, ContinuousAt F z)
    (hφ : ∀ β, ∀ i ∈ J β, ∀ z ∈ U,
      DifferentiableAt ℝ (fun y => φ β i (F y)) z)
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q κ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hκ : 0 < κ) (hstep : ∀ β, r (β + 1) = q * r β) {M : ℝ≥0}
    (hbudget : ∀ β, ∀ z ∈ U,
      r β * (∑ i ∈ J β, ‖fderiv ℝ (fun y => φ β i (F y)) z‖) ≤ (M : ℝ))
    (n : ℕ) {a : E} (ha : a ∈ U) {t : ℝ}
    (hpatch : U ⊆ Metric.closedBall a t)
    (hbuffer : (κ / q) * (M : ℝ) * t ≤
      nestedCutoffScale (fun β => κ / q * r β) S n (F a) / 2)
    (s : ℝ) (hs : 0 ≤ s) :
    let R := fun z => nestedCutoffScale (fun β => κ / q * r β) S n (F z)
    LipschitzOnWith (⟨κ / q, (div_pos hκ hq).le⟩ * M) R U ∧
      0 < R a ∧
      ∀ z ∈ U,
        R a / 2 ≤ R z ∧ R z ≤ 3 * R a / 2 ∧
        s * (∑ i,
          ‖fderiv ℝ (fun y => nestedCutoffPartition J φ S n i (F y)) z‖) ≤
            (2 * s / R a) * (2 * (κ / q) * (1 + q⁻¹) * (M : ℝ)) := by
  classical
  let c : ℕ → ℝ := fun β => κ / q * r β
  let R : E → ℝ := fun z => nestedCutoffScale c S n (F z)
  let K : ℝ≥0 := ⟨κ / q, (div_pos hκ hq).le⟩
  change LipschitzOnWith (K * M) R U ∧ 0 < R a ∧ _
  have hcpos (β : ℕ) : 0 < c β := mul_pos (div_pos hκ hq) (hr β)
  have hcstep (β : ℕ) : c (β + 1) = q * c β := by
    dsimp only [c]
    rw [hstep]
    ring
  have hcmono : Antitone c := by
    apply antitone_nat_of_succ_le
    intro β
    rw [hcstep]
    exact mul_le_of_le_one_left (hcpos β).le hq₁
  have hcoeff (β : ℕ) : |c (β + 1) - c β| ≤ (K : ℝ) * r β := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hcmono (Nat.le_succ β)))]
    change -(c (β + 1) - c β) ≤ c β
    linarith [hcpos (β + 1)]
  have hSd (β : ℕ) (z : E) (hz : z ∈ U) :
      DifferentiableAt ℝ (fun y => S β (F y)) z := by
    have heq : (fun y => S β (F y)) = fun y => ∑ i ∈ J β, φ β i (F y) :=
      funext fun y => (hsum β (F y)).symm
    rw [heq]
    exact DifferentiableAt.fun_sum (fun i hi => hφ β i hi z hz)
  have hSbudget (β : ℕ) (z : E) (hz : z ∈ U) :
      r β * ‖fderiv ℝ (fun y => S β (F y)) z‖ ≤ (M : ℝ) := by
    have heq : (fun y => S β (F y)) = fun y => ∑ i ∈ J β, φ β i (F y) :=
      funext fun y => (hsum β (F y)).symm
    have hD : ‖fderiv ℝ (fun y => S β (F y)) z‖ ≤
        ∑ i ∈ J β, ‖fderiv ℝ (fun y => φ β i (F y)) z‖ := by
      rw [heq, fderiv_fun_sum (fun i hi => hφ β i hi z hz)]
      exact norm_sum_le _ _
    exact (mul_le_mul_of_nonneg_left hD (hr β).le).trans (hbudget β z hz)
  have hRd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ R z :=
    (hasFDerivAt_nestedCutoffScale_comp c F (fun β => hSd β z hz) n).differentiableAt
  have hRD (z : E) (hz : z ∈ U) : ‖fderiv ℝ R z‖ ≤ (K : ℝ) * (M : ℝ) :=
    norm_fderiv_nestedCutoffScale_comp_le c r M K F (hF z hz)
      (fun β => hSd β z hz) hnest hcoeff (fun β => hSbudget β z hz) n
  have hLip : LipschitzOnWith (K * M) R U :=
    hU.lipschitzOnWith_of_nnnorm_fderiv_le hRd
      (fun z hz => NNReal.coe_le_coe.mp (hRD z hz))
  have hRa : 0 < R a := by
    have hh := nestedCutoffScale_mem_Icc (fun β => hS β (F a))
      (antitone_of_nested_cutoffs hS hnest (F a)) c n
      (fun β hβ => (⟨hcmono hβ, hcmono (Nat.zero_le β)⟩ :
        c β ∈ Icc (c (n + 1)) (c 0)))
    exact (hcpos (n + 1)).trans_le hh.1
  refine ⟨hLip, hRa, ?_⟩
  intro z hz
  have hnorm := hU.norm_image_sub_le_of_norm_fderiv_le hRd hRD ha hz
  rw [Real.norm_eq_abs] at hnorm
  have hza : ‖z - a‖ ≤ t := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hpatch hz
  have hL : 0 ≤ (K : ℝ) * (M : ℝ) := mul_nonneg K.coe_nonneg M.coe_nonneg
  have hbuffer' : (K : ℝ) * (M : ℝ) * t ≤ R a / 2 := hbuffer
  have hclose : |R z - R a| ≤ R a / 2 :=
    hnorm.trans ((mul_le_mul_of_nonneg_left hza hL).trans hbuffer')
  obtain ⟨hleft, hright⟩ := abs_le.mp hclose
  have hlower : R a / 2 ≤ R z := by linarith
  have hupper : R z ≤ 3 * R a / 2 := by linarith
  refine ⟨hlower, hupper, ?_⟩
  let D : ℝ := ∑ i,
    ‖fderiv ℝ (fun y => nestedCutoffPartition J φ S n i (F y)) z‖
  have hDn : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvariable : R z * D ≤ 2 * (κ / q) * (1 + q⁻¹) * (M : ℝ) :=
    sum_norm_fderiv_nestedCutoffPartition_comp_at_scale_le hφn hsum hS hcont hnest F
      (hF z hz) (fun β i hi => hφ β i hi z hz) hr hq hq₁ hκ hstep
      (fun β => hbudget β z hz) n
  have hscaled : (R a / 2) * D ≤ 2 * (κ / q) * (1 + q⁻¹) * (M : ℝ) :=
    (mul_le_mul_of_nonneg_right hlower hDn).trans hvariable
  change s * D ≤ (2 * s / R a) * (2 * (κ / q) * (1 + q⁻¹) * (M : ℝ))
  calc
    s * D = (2 * s / R a) * ((R a / 2) * D) := by
      field_simp [hRa.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by positivity)


end FixedScale

end
