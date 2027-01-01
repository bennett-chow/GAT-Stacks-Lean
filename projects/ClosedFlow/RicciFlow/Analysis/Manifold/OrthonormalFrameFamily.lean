/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt

/-! # Continuous Gram–Schmidt for a varying family of bilinear forms

Let `G x` be a family of symmetric bilinear forms on a finite-dimensional real normed space `E`,
with `x ↦ G x u w` continuous at `x₀` for every fixed `u, w`. A `G x₀`-orthonormal family
`e₀ : Fin d → E` extends to a family `e x`, continuous at `x₀` with `e x₀ = e₀`, which is
`G x`-orthonormal for `x` near `x₀` (`exists_orthonormalFrameFamily`).

The proof is Gram–Schmidt by induction on `d`, orthonormalising `e₀ 0` against the frame obtained
for `Fin.tail e₀`: `v x = e₀ 0 - ∑ⱼ G x (e₀ 0) (e' x j) • e' x j` and
`e x 0 = v x / √(G x (v x) (v x))`.
The only analytic input is joint continuity of `x ↦ G x (u x) (w x)` for `u, w` continuous at
`x₀` (`continuousAt_bilin_apply`), obtained by expanding `G x` in a basis of `E`.

Everything here is proved; this closes the child (Ls-1) of Bamler III, Theorem 2.18 (via
`RicciFlow.Bamler.Structure.orthonormalFrameFamily`).
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace RicciFlow.Analysis.Manifold

section OrthonormalFrameFamily

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear map expanded in a finite basis. -/
theorem clm_apply_eq_sum_basis {ι F : Type*} [Fintype ι] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (b : Module.Basis ι ℝ E) (L : E →L[ℝ] F) (p : E) :
    L p = ∑ a, b.repr p a • L (b a) := by
  conv_lhs => rw [← b.sum_repr p]
  rw [map_sum]
  simp only [map_smul]

/-- A continuous bilinear form expanded in a finite basis. -/
theorem bilin_apply_eq_sum_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (T : E →L[ℝ] E →L[ℝ] ℝ) (p q : E) :
    T p q = ∑ a, ∑ c, (b.repr p a * b.repr q c) * T (b a) (b c) := by
  rw [clm_apply_eq_sum_basis b T p, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, clm_apply_eq_sum_basis b (T (b a)) q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_mul, mul_assoc]

/-- Joint continuity of a family of bilinear forms on a finite-dimensional space: if
`x ↦ G x u w` is continuous at `x₀` for all fixed `u, w`, then `x ↦ G x (u x) (w x)` is
continuous at `x₀` for `u, w` continuous at `x₀`. -/
theorem continuousAt_bilin_apply [FiniteDimensional ℝ E] (G : X → E →L[ℝ] E →L[ℝ] ℝ) {x₀ : X}
    (hG : ∀ u w, ContinuousAt (fun x => G x u w) x₀) {u w : X → E} (hu : ContinuousAt u x₀)
    (hw : ContinuousAt w x₀) : ContinuousAt (fun x => G x (u x) (w x)) x₀ := by
  let b := Module.finBasis ℝ E
  have hcoord : ∀ a, Continuous fun p : E => b.repr p a := fun a =>
    (b.coord a).continuous_of_finiteDimensional.congr fun p => b.coord_apply a p
  have h : (fun x => G x (u x) (w x)) =
      fun x => ∑ a, ∑ c, (b.repr (u x) a * b.repr (w x) c) * G x (b a) (b c) :=
    funext fun x => bilin_apply_eq_sum_basis b (G x) (u x) (w x)
  rw [h]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun c _ => ?_
  exact ((((hcoord a).continuousAt.comp hu).fun_mul
    ((hcoord c).continuousAt.comp hw)).fun_mul (hG (b a) (b c)))

/-- **Continuous Gram–Schmidt.** Let `G x` be symmetric bilinear forms on a finite-dimensional
real space `E`, with `x ↦ G x u w` continuous at `x₀` for all fixed `u, w`. Every
`G x₀`-orthonormal family `e₀ : Fin d → E` extends to a family `e x` continuous at `x₀`, with
`e x₀ = e₀`, that is `G x`-orthonormal for `x` near `x₀`. -/
theorem exists_orthonormalFrameFamily [FiniteDimensional ℝ E] (G : X → E →L[ℝ] E →L[ℝ] ℝ)
    (x₀ : X) (hsymm : ∀ x u w, G x u w = G x w u)
    (hG : ∀ u w, ContinuousAt (fun x => G x u w) x₀) :
    ∀ {d : ℕ} (e₀ : Fin d → E), (∀ i j, G x₀ (e₀ i) (e₀ j) = if i = j then 1 else 0) →
      ∃ e : X → Fin d → E, ContinuousAt e x₀ ∧ e x₀ = e₀ ∧
        ∀ᶠ x in 𝓝 x₀, ∀ i j, G x (e x i) (e x j) = if i = j then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro e₀ _
    exact ⟨fun _ => e₀, continuousAt_const, rfl, Eventually.of_forall fun _ i => Fin.elim0 i⟩
  | succ d ih =>
    intro e₀ h₀
    obtain ⟨e', he'c, he'0, he'o⟩ := ih (Fin.tail e₀) fun i j => by
      have h := h₀ i.succ j.succ
      by_cases hij : i = j
      · rw [ite_eq_left (congrArg Fin.succ hij)] at h
        rw [ite_eq_left hij]
        exact h
      · rw [ite_eq_right fun h' => hij (Fin.succ_injective _ h')] at h
        rw [ite_eq_right hij]
        exact h
    have he'j : ∀ j, ContinuousAt (fun x => e' x j) x₀ := continuousAt_pi.1 he'c
    let w : E := e₀ 0
    let v : X → E := fun x => w - ∑ j, G x w (e' x j) • e' x j
    let nn : X → ℝ := fun x => G x (v x) (v x)
    have hw0 : ∀ j, G x₀ w (e' x₀ j) = 0 := fun j => by
      have h := h₀ 0 j.succ
      rw [ite_eq_right (Fin.succ_ne_zero j).symm] at h
      rw [he'0]
      exact h
    have hv0 : v x₀ = w := by
      change w - ∑ j, G x₀ w (e' x₀ j) • e' x₀ j = w
      simp only [hw0, zero_smul, Finset.sum_const_zero, sub_zero]
    have hv : ContinuousAt v x₀ := by
      change ContinuousAt (fun x => w - ∑ j, G x w (e' x j) • e' x j) x₀
      refine continuousAt_const.fun_sub (tendsto_finsetSum _ fun j _ => ?_)
      exact (continuousAt_bilin_apply G hG (u := fun _ => w) continuousAt_const
        (he'j j)).fun_smul (he'j j)
    have hn : ContinuousAt nn x₀ := continuousAt_bilin_apply G hG hv hv
    have hn0 : nn x₀ = 1 := by
      change G x₀ (v x₀) (v x₀) = 1
      have h := h₀ 0 0
      rw [ite_eq_left rfl] at h
      rw [hv0]
      exact h
    have hsq : ContinuousAt (fun x => (√(nn x))⁻¹) x₀ :=
      hn.sqrt.fun_inv₀ (by simp [hn0])
    let e : X → Fin (d + 1) → E := fun x =>
      Fin.cons (α := fun _ : Fin (d + 1) => E) ((√(nn x))⁻¹ • v x) (e' x)
    have he0 : ∀ x, e x 0 = (√(nn x))⁻¹ • v x := fun x => Fin.cons_zero _ _
    have heS : ∀ x (j : Fin d), e x j.succ = e' x j := fun x j => Fin.cons_succ _ _ _
    refine ⟨e, ContinuousAt.finCons (A := fun _ => E) (hsq.fun_smul hv) he'c, ?_, ?_⟩
    · change Fin.cons (α := fun _ : Fin (d + 1) => E) ((√(nn x₀))⁻¹ • v x₀) (e' x₀) = e₀
      rw [hn0, hv0, he'0, Real.sqrt_one, inv_one, one_smul]
      exact Fin.cons_self_tail e₀
    · have h1 : ∀ᶠ y in 𝓝 (nn x₀), (0 : ℝ) < y :=
        eventually_gt_nhds (by rw [hn0]; exact one_pos)
      have hpos : ∀ᶠ x in 𝓝 x₀, 0 < nn x := Filter.Tendsto.eventually hn h1
      filter_upwards [hpos, he'o] with x hx ho
      have hsl : ∀ (s : ℝ) (a b : E), G x (s • a) b = s * G x a b := fun s a b => by simp
      have hsr : ∀ (s : ℝ) (a b : E), G x a (s • b) = s * G x a b := fun s a b => by simp
      have hvj : ∀ j, G x (v x) (e' x j) = 0 := by
        intro j
        change G x (w - ∑ k, G x w (e' x k) • e' x k) (e' x j) = 0
        simp [ho]
      have hnn : G x (v x) (v x) = nn x := rfl
      intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          rw [he0, hsl, hsr, ite_eq_left rfl, hnn, ← mul_assoc, ← mul_inv,
            Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']
        | succ j =>
          rw [he0, heS, hsl, hvj, mul_zero, ite_eq_right (Fin.succ_ne_zero j).symm]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [he0, heS, hsr, hsymm x (e' x i) (v x), hvj, mul_zero,
            ite_eq_right (Fin.succ_ne_zero i)]
        | succ j =>
          rw [heS, heS, ho i j]
          by_cases hij : i = j
          · rw [ite_eq_left hij, ite_eq_left (congrArg Fin.succ hij)]
          · rw [ite_eq_right hij, ite_eq_right fun h' => hij (Fin.succ_injective _ h')]

end OrthonormalFrameFamily

end RicciFlow.Analysis.Manifold
