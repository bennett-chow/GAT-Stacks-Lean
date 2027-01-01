/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.KernelChainIterates
import RicciFlow.Analysis.Integration.OrderedTimeSimplex

/-!
# Actual causal spacetime products and strict time ordering

The finite spacetime product uses precisely the original spatial factors at
the inserted times. Causality removes every tuple outside the strict simplex.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
namespace HeatKernel

/-- The original spacetime edge restricted to its two actual ordered times.
The natural index is extended by zero only beyond the finite chain. -/
def spacetimeChainFactor {X : Type*} (F : ℕ → (ℝ × X) → (ℝ × X) → ℝ)
    (n : ℕ) (s t : ℝ) (v : Fin n → ℝ) (i : ℕ) (x y : X) : ℝ :=
  if hi : i < n + 1 then
    let z : Fin (n + 2) → ℝ := Fin.cons t (Fin.snoc v s)
    F i (z (⟨i, hi⟩ : Fin (n + 1)).castSucc, x)
      (z (⟨i, hi⟩ : Fin (n + 1)).succ, y)
  else 0

/-- Pairing the time and spatial tuples commutes with inserting both endpoints. -/
theorem cons_snoc_spacetime {X : Type*} (n : ℕ) (s t : ℝ) (x y : X)
    (v : Fin n → ℝ) (w : Fin n → X) :
    (Fin.cons (t, x) (Fin.snoc (fun i => (v i, w i)) (s, y)) : Fin (n + 2) → ℝ × X) =
      fun j => ((Fin.cons t (Fin.snoc v s) : Fin (n + 2) → ℝ) j,
        (Fin.cons x (Fin.snoc w y) : Fin (n + 2) → X) j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

/-- The actual spacetime product is the actual spatial product at the same times. -/
theorem realKernelChainProduct_spacetime {X : Type*}
    (F : ℕ → (ℝ × X) → (ℝ × X) → ℝ) (n : ℕ) (s t : ℝ) (x y : X)
    (v : Fin n → ℝ) (w : Fin n → X) :
    realKernelChainProduct F n (t, x) (s, y) (fun i => (v i, w i)) =
      realKernelChainProduct (spacetimeChainFactor F n s t v) n x y w := by
  unfold realKernelChainProduct
  rw [cons_snoc_spacetime]
  apply Finset.prod_congr rfl
  intro i _
  simp only [spacetimeChainFactor, dite_eq_left i.isLt]

/-- Every intermediate time of a strictly ordered tuple lies strictly between
the external endpoints. -/
theorem orderedTimeSimplex_intermediate (n : ℕ) (s t : ℝ) (v : Fin n → ℝ)
    (hv : v ∈ orderedTimeSimplex n s t) (i : Fin n) : s < v i ∧ v i < t := by
  let z : Fin (n + 2) → ℝ := Fin.cons t (Fin.snoc v s)
  have hz : StrictAnti z := Fin.strictAnti_iff_succ_lt.mpr hv
  have hi : z i.castSucc.succ = v i := by simp [z]
  have hlast : z (Fin.last (n + 1)) = s := by simp [z]
  have hzero : z 0 = t := rfl
  constructor
  · have h := hz (show i.castSucc.succ < Fin.last (n + 1) by
      change i.val + 1 < n + 1
      omega)
    rwa [hi, hlast] at h
  · have h := hz (show (0 : Fin (n + 2)) < i.castSucc.succ by simp)
    rwa [hi, hzero] at h

/-- Strictly ordered times belong to every closed carrier containing the endpoints. -/
theorem orderedTimeSimplex_subset_cube (n : ℕ) {a b s t : ℝ}
    (has : a ≤ s) (htb : t ≤ b) :
    orderedTimeSimplex n s t ⊆ univ.pi (fun _ : Fin n => Icc a b) := by
  intro v hv i _
  obtain ⟨hsi, hit⟩ := orderedTimeSimplex_intermediate n s t v hv i
  exact ⟨has.trans hsi.le, hit.le.trans htb⟩

/-- A causal original factor vanishes on any nonordered tuple, so the signed
product is supported in the strict time simplex, including all diagonal faces. -/
theorem realKernelChainProduct_eq_zero_of_not_ordered {X : Type*}
    (F : ℕ → (ℝ × X) → (ℝ × X) → ℝ) (n : ℕ)
    (hcausal : ∀ i ≤ n, ∀ p q, p.1 ≤ q.1 → F i p q = 0)
    (s t : ℝ) (x y : X) (v : Fin n → ℝ)
    (hv : v ∉ orderedTimeSimplex n s t) (w : Fin n → X) :
    realKernelChainProduct (spacetimeChainFactor F n s t v) n x y w = 0 := by
  classical
  let z : Fin (n + 2) → ℝ := Fin.cons t (Fin.snoc v s)
  have hn : ¬ ∀ i : Fin (n + 1), z i.succ < z i.castSucc := hv
  obtain ⟨i, hi⟩ := not_forall.mp hn
  unfold realKernelChainProduct
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [spacetimeChainFactor, dite_eq_left i.isLt]
  exact hcausal i.val (Nat.le_of_lt_succ i.isLt) _ _ (le_of_not_gt hi)

/-- The actual spatial integral vanishes outside strict time ordering, with no
integrability assumption needed for this algebraic zero statement. -/
theorem spatialChainIntegral_eq_zero_of_not_ordered {X : Type*} [MeasurableSpace X]
    (F : ℕ → (ℝ × X) → (ℝ × X) → ℝ) (n : ℕ)
    (hcausal : ∀ i ≤ n, ∀ p q, p.1 ≤ q.1 → F i p q = 0)
    (μ : ℝ → Measure X) (s t : ℝ) (x y : X) (v : Fin n → ℝ)
    (hv : v ∉ orderedTimeSimplex n s t) :
    (∫ w : Fin n → X, realKernelChainProduct (spacetimeChainFactor F n s t v) n x y w
      ∂Measure.pi (fun i => μ (v i))) = 0 := by
  have he : realKernelChainProduct (spacetimeChainFactor F n s t v) n x y = fun _ => 0 :=
    funext (realKernelChainProduct_eq_zero_of_not_ordered F n hcausal s t x y v hv)
  rw [he, integral_zero]

end HeatKernel
