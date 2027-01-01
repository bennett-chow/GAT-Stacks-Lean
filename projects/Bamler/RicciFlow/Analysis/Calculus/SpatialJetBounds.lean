/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Families
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform bounds and parameter variation of actual spatial jets

Joint regularity controls actual spatial derivative fields on compact cores.
On a compact convex parameter set, one more joint derivative gives a uniform
Lipschitz bound in the parameter. Derivatives are taken on the original open
domain, before restriction to the compact core.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial differentiation of a joint family retains the remaining finite
joint regularity on its open product domain. -/
theorem contDiffOn_iteratedFDeriv_prod_slice
    {f : P × E → F} {U : Set P} {V : Set E} {n m : ℕ∞ω}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ n f (U ×ˢ V))
    (q : ℕ) (hmq : m + q ≤ n) :
    ContDiffOn ℝ m
      (fun p : P × E => iteratedFDeriv ℝ q (fun y => f (p.1, y)) p.2)
      (U ×ˢ V) := by
  have hfull : ContDiffOn ℝ m (iteratedFDeriv ℝ q f) (U ×ˢ V) := fun p hp =>
    ((hf.contDiffAt ((hU.prod hV).mem_nhds hp)).iteratedFDeriv_right hmq).contDiffWithinAt
  let B := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin q => ContinuousLinearMap.inr ℝ P E)
  refine (B.contDiff.comp_contDiffOn hfull).congr ?_
  intro p hp
  have hh := iteratedFDerivWithin_prod_slice hU hV.uniqueDiffOn hf hp.1 hp.2 q
    (le_trans (le_add_of_nonneg_left (show 0 ≤ m from zero_le)) hmq)
  simpa only [B, Function.comp_apply,
    iteratedFDerivWithin_of_isOpen q hV hp.2,
    iteratedFDerivWithin_of_isOpen q (hU.prod hV) hp,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply] using hh

/-- A smooth joint family has uniformly bounded spatial jets, with a single
parameter Lipschitz constant through every prescribed finite order. The compact
spatial core need not be convex or have interior. -/
theorem exists_uniform_spatial_jet_bound_and_lipschitz
    {f : P × E → F} {U J : Set P} {V K : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (U ×ˢ V))
    (hJ : IsCompact J) (hJU : J ⊆ U) (hJconv : Convex ℝ J)
    (hK : IsCompact K) (hKV : K ⊆ V) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ p ∈ J, ∀ x ∈ K, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (fun y => f (p, y)) x‖ ≤ C) ∧
      (∀ p ∈ J, ∀ r ∈ J, ∀ x ∈ K, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (fun y => f (p, y)) x -
          iteratedFDeriv ℝ q (fun y => f (r, y)) x‖ ≤ C * ‖p - r‖) := by
  classical
  have hsingle (q : Fin (m + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      (∀ p ∈ J, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ q.val (fun y => f (p, y)) x‖ ≤ C) ∧
      (∀ p ∈ J, ∀ r ∈ J, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ q.val (fun y => f (p, y)) x -
          iteratedFDeriv ℝ q.val (fun y => f (r, y)) x‖ ≤ C * ‖p - r‖) := by
    let H : P × E → E [×q.val]→L[ℝ] F :=
      fun p => iteratedFDeriv ℝ q.val (fun y => f (p.1, y)) p.2
    have hH : ContDiffOn ℝ ∞ H (U ×ˢ V) :=
      contDiffOn_iteratedFDeriv_prod_slice hU hV hf q.val (by simp)
    have hdH : ContDiffOn ℝ ∞ (fderiv ℝ H) (U ×ˢ V) :=
      hH.fderiv_of_isOpen (hU.prod hV) (by simp)
    obtain ⟨C₀, hC₀⟩ := (hJ.prod hK).exists_bound_of_continuousOn (f := H)
      (hH.continuousOn.mono (prod_mono hJU hKV))
    obtain ⟨C₁, hC₁⟩ := (hJ.prod hK).exists_bound_of_continuousOn (f := fderiv ℝ H)
      (hdH.continuousOn.mono (prod_mono hJU hKV))
    refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_, ?_⟩
    · intro p hp x hx
      exact (hC₀ (p, x) ⟨hp, hx⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro p hp r hr x hx
      have hconv : Convex ℝ (J ×ˢ {x}) := hJconv.prod (convex_singleton x)
      have hb : ∀ z ∈ J ×ˢ {x}, ‖fderiv ℝ H z‖ ≤ max 0 (max C₀ C₁) := by
        rintro ⟨z, y⟩ ⟨hz, hy⟩
        have hyx : y = x := hy
        subst y
        exact (hC₁ (z, x) ⟨hz, hx⟩).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have hdiff : ∀ z ∈ J ×ˢ {x}, DifferentiableAt ℝ H z := by
        rintro ⟨z, y⟩ ⟨hz, hy⟩
        have hyx : y = x := hy
        subst y
        exact (hH.contDiffAt ((hU.prod hV).mem_nhds ⟨hJU hz, hKV hx⟩)).differentiableAt
          (by simp)
      have hh := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hb
        (show (r, x) ∈ J ×ˢ {x} from ⟨hr, rfl⟩)
        (show (p, x) ∈ J ×ˢ {x} from ⟨hp, rfl⟩)
      simpa only [H, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg (p - r))] using hh
  choose C hC hbound hdiff using hsingle
  refine ⟨∑ q, C q, Finset.sum_nonneg (fun q _ => hC q), ?_, ?_⟩
  · intro p hp x hx q hq
    exact (hbound ⟨q, by omega⟩ p hp x hx).trans
      (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ _))
  · intro p hp r hr x hx q hq
    apply (hdiff ⟨q, by omega⟩ p hp r hr x hx).trans
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ _)) (norm_nonneg _)

/-- The same constant can be chosen for finitely many coefficient families,
each on its own original open domain and compact spatial core. -/
theorem exists_uniform_finite_spatial_jet_bound_and_lipschitz
    {ι : Type*} [Finite ι] {f : ι → P × E → F} {U J : Set P} {V K : ι → Set E}
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U ×ˢ V i))
    (hJ : IsCompact J) (hJU : J ⊆ U) (hJconv : Convex ℝ J)
    (hK : ∀ i, IsCompact (K i)) (hKV : ∀ i, K i ⊆ V i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, ∀ p ∈ J, ∀ x ∈ K i, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (fun y => f i (p, y)) x‖ ≤ C) ∧
      (∀ i, ∀ p ∈ J, ∀ r ∈ J, ∀ x ∈ K i, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (fun y => f i (p, y)) x -
          iteratedFDeriv ℝ q (fun y => f i (r, y)) x‖ ≤ C * ‖p - r‖) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose C hC hbound hdiff using fun i =>
    exists_uniform_spatial_jet_bound_and_lipschitz hU (hV i) (hf i)
      hJ hJU hJconv (hK i) (hKV i) m
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_, ?_⟩
  · intro i p hp x hx q hq
    exact (hbound i p hp x hx q hq).trans
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _))
  · intro i p hp r hr x hx q hq
    exact (hdiff i p hp r hr x hx q hq).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)) (norm_nonneg _))

end DifferentialGeometry.Analysis
