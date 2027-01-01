/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import NoLineSplit
import RootLabels
import SimpleRootDerivative

/-! # Preconnectedness of the ordinary root locus

On the good principal open, an open separation would select two monic
factors whose coefficients are holomorphic along coordinate lines. Their
degrees are both positive somewhere. This contradicts irreducibility.
-/

open Set Filter Function Polynomial
open scoped Topology

namespace MMPCheck

private theorem differentiable_product_coeff (A : Finset ℂ) (w : ℂ → ℂ → ℂ)
    (a : ℂ) (h : ∀ z ∈ A, DifferentiableAt ℂ (w z) a) (n : ℕ) :
    DifferentiableAt ℂ (fun t => (∏ z ∈ A, (X - C (w z t))).coeff n) a := by
  classical
  induction A using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableAt_const _
  | @insert z A hz ih =>
    have dz := h z (Finset.mem_insert_self _ _)
    have hA := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simp only [Finset.prod_insert hz]
    cases n with
    | zero =>
      have d := hA 0
      simp only [coeff_zero_eq_eval_zero] at d
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C]
      exact ((differentiableAt_const _).sub dz).mul d
    | succ n =>
      simp only [coeff_X_sub_C_mul]
      exact (hA n).sub (dz.mul (hA (n + 1)))

variable {d : ℕ}

/-- At each point take local labels centered at that point. The
coefficients agree on a whole neighborhood with the labeled product. -/
theorem selected_holomorphic (q : Polynomial (MvPolynomial (Fin d) ℂ)) (hm : q.Monic)
    (hr : 0 < q.natDegree) (D : MvPolynomial (Fin d) ℂ)
    (hs : ∀ y ∈ normalizationOpen D, (atBase q y).Separable)
    (u v : Set ((Fin d → ℂ) × ℂ)) (hu : IsOpen u) (hv : IsOpen v)
    (cov : rootLocus q D ⊆ u ∪ v)
    (disj : ¬(rootLocus q D ∩ (u ∩ v)).Nonempty) : LineHolomorphic D (selectedFactor q u) := by
  intro x hx i n
  obtain ⟨A, w, hw, he⟩ := local_selected_factor q hm hr D hs u v hu hv cov disj x hx
  let t := fun z => update x i z
  have ht : Tendsto t (𝓝 (x i)) (𝓝 x) := by
    have ct : Continuous t := continuous_const.update i continuous_id
    have c := ct.tendsto (x i)
    rw [show t (x i) = x from update_eq_self i x] at c
    exact c
  have h (z : ℂ) (hz : z ∈ A) : DifferentiableAt ℂ (fun b => w z (t b)) (x i) := by
    obtain ⟨root, ct⟩ := hw z hz
    apply differentiable_root_on_line q x i (hs x hx) _ _ (fun b => root (t b))
    change Tendsto (w z ∘ t) (𝓝 (x i)) (𝓝 (w z (t (x i))))
    rw [show t (x i) = x from update_eq_self i x]
    exact ct.tendsto.comp ht
  apply (differentiable_product_coeff A (fun z b => w z (t b)) _ h n).congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with b hb
  exact congrArg (fun p : ℂ[X] => p.coeff n) hb

/-- The analytic premise in the affine normalization argument. -/
theorem simple_root_preconnected : SimpleRootPreconnected := by
  intro d q hm hr hir D _ hs u v hu hv cov mu mv
  by_contra disj
  obtain ⟨a, ha, h₁, h₂⟩ := common_parameter q hm hr D u v hu hv cov mu mv
  have hf := selected_holomorphic q hm hr D hs u v hu hv cov disj
  have hg := selected_holomorphic q hm hr D hs v u hv hu
    (by rwa [union_comm]) (by rwa [inter_comm v u])
  refine no_holomorphic_split q hm hir D _ _ hf hg ?_ a ha
    ⟨selected_degree_pos q hm u a h₁, selected_degree_pos q hm v a h₂⟩
  intro x hx
  exact ⟨selected_monic q u x, selected_monic q v x,
    selected_product q hm D u v cov disj x hx (hs x hx)⟩

end MMPCheck
