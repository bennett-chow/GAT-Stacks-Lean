/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteCovariantComponentBounds
import RicciFlow.Analysis.Calculus.FiniteJetRealization

/-!
# Finite covariant components depend only on the actual finite jet

The coordinate recurrence is linear at its exact finite differentiability
order. The same-order bound applied to a zero jet then proves pointwise jet
locality, including ordinary derivatives of the covariant components.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open FiniteJetBounds
namespace FiniteCovariantComponents
variable {E Idx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Idx]

/-- Subtraction commutes with the genuine finite coordinate recurrence. -/
theorem coordinateIterate_sub {U : Set E} (hU : IsOpen U) (v : Idx → E)
    (Γ : E → Idx → Idx → Idx → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ x i j k) U)
    {f g : E → ℝ} {m : ℕ} (hf : ContDiffOn ℝ m f U) (hg : ContDiffOn ℝ m g U) :
    ∀ x ∈ U, ∀ a : Fin (0 + m) → Idx,
      coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z - g z) m x a =
        coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z) m x a -
          coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => g z) m x a := by
  classical
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro x hx a
    have ih' := ih (hf.of_le (by simp)) (hg.of_le (by simp))
    have he : (fun y => coordinateIterate v Γ
        (fun z (_ : Fin 0 → Idx) => f z - g z) m y (Fin.tail a)) =ᶠ[𝓝 x]
        (fun y => coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z) m y (Fin.tail a) -
          coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => g z) m y (Fin.tail a)) :=
      eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih' y hy (Fin.tail a))
    have hfc := contDiffOn_coordinateIterate hU v Γ
      (fun z (_ : Fin 0 → Idx) => f z) m 1
      (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hf) (Fin.tail a)
    have hgc := contDiffOn_coordinateIterate hU v Γ
      (fun z (_ : Fin 0 → Idx) => g z) m 1
      (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hg) (Fin.tail a)
    simp only [coordinateIterate_succ]
    rw [he.fderiv_eq]
    rw [fderiv_fun_sub ((hfc.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
      ((hgc.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)]
    simp only [ih' x hx, mul_sub, Finset.sum_sub_distrib, sub_apply]
    ring

/-- Agreement of ordinary input jets through m+q implies agreement of
all ordinary q-jets of the actual mth covariant components at the point. -/
theorem coordinateIterate_jet_congr {U : Set E} (hU : IsOpen U) (v : Idx → E)
    (Γ : E → Idx → Idx → Idx → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ x i j k) U)
    {f g : E → ℝ} {m q : ℕ} (hf : ContDiffOn ℝ (m + q : ℕ) f U)
    (hg : ContDiffOn ℝ (m + q : ℕ) g U) {x : E} (hx : x ∈ U)
    (hjet : ∀ k ≤ m + q, iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x)
    (a : Fin (0 + m) → Idx) {k : ℕ} (hk : k ≤ q) :
    iteratedFDeriv ℝ k (fun y => coordinateIterate v Γ
      (fun z (_ : Fin 0 → Idx) => f z) m y a) x =
        iteratedFDeriv ℝ k (fun y => coordinateIterate v Γ
          (fun z (_ : Fin 0 → Idx) => g z) m y a) x := by
  classical
  have hzero : jetSum (m + q) (f - g) x = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j ≤ m + q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [iteratedFDeriv_sub_apply
      ((hf.of_le (by exact_mod_cast hjm)).contDiffAt (hU.mem_nhds hx))
      ((hg.of_le (by exact_mod_cast hjm)).contDiffAt (hU.mem_nhds hx)), hjet j hjm, sub_self,
      norm_zero]
  obtain ⟨C, _, hb⟩ := exists_coordinateIterate_jet_bound hU isCompact_singleton
    (singleton_subset_iff.mpr hx) v Γ hΓ m q
  have hz := hb (f - g) (hf.sub hg) x (mem_singleton x) a k hk
  rw [hzero, mul_zero] at hz
  have he : (fun y => coordinateIterate v Γ
        (fun z (_ : Fin 0 → Idx) => (f - g) z) m y a) =ᶠ[𝓝 x]
        (fun y => coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z) m y a -
          coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => g z) m y a) :=
    eventually_of_mem (hU.mem_nhds hx) (fun y hy => coordinateIterate_sub hU v Γ hΓ
      (hf.of_le (by exact_mod_cast Nat.le_add_right m q))
      (hg.of_le (by exact_mod_cast Nat.le_add_right m q)) y hy a)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds] at hz
  have hfc := contDiffOn_coordinateIterate hU v Γ
    (fun z (_ : Fin 0 → Idx) => f z) m q
    (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hf) a
  have hgc := contDiffOn_coordinateIterate hU v Γ
    (fun z (_ : Fin 0 → Idx) => g z) m q
    (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hg) a
  change ‖iteratedFDeriv ℝ k
    ((fun y => coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z) m y a) -
      (fun y => coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => g z) m y a)) x‖ ≤ 0 at hz
  rw [iteratedFDeriv_sub_apply
    ((hfc.of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hx))
    ((hgc.of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hx))] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

end FiniteCovariantComponents
