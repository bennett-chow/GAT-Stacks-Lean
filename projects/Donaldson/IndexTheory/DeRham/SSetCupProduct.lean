import IndexTheory.DeRham.SSetCohomology
import IndexTheory.DeRham.SmoothCupProduct

/-! # The cup product on real simplicial cochains

The Alexander–Whitney cup product of real simplicial cochains, its Leibniz rule, and the induced
product on cohomology.
-/

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

universe u

/-! ### The Alexander–Whitney cup product of simplicial cochains -/

section SSetCup

variable {X : SSet.{u}}

/-- The `a`-dimensional sub-simplex of an `N`-simplex on the vertices `s, …, s + a`
(for `s + a ≤ N`); `ssetSub σ 0 p _` is the front `p`-face and `ssetSub σ p q _` the back
`q`-face of a `(p + q)`-simplex. -/
def ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a ≤ N) : X _⦋a⦌ :=
  X.map (SimplexCategory.subinterval s a h).op σ

private theorem subinterval_comp_δ_of_eq {s a N : ℕ} (i : Fin (N + 2)) (j : Fin (a + 2))
    (hij : (i : ℕ) = s + j) (h : s + a ≤ N) :
    SimplexCategory.subinterval s a h ≫ SimplexCategory.δ i =
      SimplexCategory.δ j ≫ SimplexCategory.subinterval s (a + 1) (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change (i.succAbove ⟨m.val + s, by omega⟩).val = (j.succAbove m).val + s
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem subinterval_comp_δ_of_le {s a N : ℕ} (i : Fin (N + 2)) (hi : (i : ℕ) ≤ s)
    (h : s + a ≤ N) :
    SimplexCategory.subinterval s a h ≫ SimplexCategory.δ i =
      SimplexCategory.subinterval (s + 1) a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change (i.succAbove ⟨m.val + s, by omega⟩).val = m.val + (s + 1)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem subinterval_comp_δ_of_lt {s a N : ℕ} (i : Fin (N + 2))
    (hi : s + a + 1 ≤ (i : ℕ)) (h : s + a ≤ N) :
    SimplexCategory.subinterval s a h ≫ SimplexCategory.δ i =
      SimplexCategory.subinterval s a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change (i.succAbove ⟨m.val + s, by omega⟩).val = m.val + s
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem δ_last_comp_subinterval {s a N : ℕ} (h : s + a + 1 ≤ N) :
    SimplexCategory.δ (Fin.last (a + 1)) ≫ SimplexCategory.subinterval s (a + 1) h =
      SimplexCategory.subinterval s a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change ((Fin.last (a + 1)).succAbove m).val + s = m.val + s
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ,
    Fin.val_last]
  split_ifs <;> omega

private theorem δ_zero_comp_subinterval {s a N : ℕ} (h : s + a + 1 ≤ N) :
    SimplexCategory.δ (0 : Fin (a + 2)) ≫ SimplexCategory.subinterval s (a + 1) h =
      SimplexCategory.subinterval (s + 1) a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change ((0 : Fin (a + 2)).succAbove m).val + s = m.val + (s + 1)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ,
    Fin.val_zero]
  split_ifs <;> omega

theorem ssetSub_δ_of_eq {N : ℕ} (σ : X _⦋N + 1⦌) (s a : ℕ) (i : Fin (N + 2))
    (j : Fin (a + 2)) (hij : (i : ℕ) = s + j) (h : s + a ≤ N) :
    ssetSub (X.δ i σ) s a h = X.δ j (ssetSub σ s (a + 1) (by omega)) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N + 1⦌ => X.map θ.op σ)
    (subinterval_comp_δ_of_eq i j hij h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem ssetSub_δ_of_le {N : ℕ} (σ : X _⦋N + 1⦌) (s a : ℕ) (i : Fin (N + 2))
    (hi : (i : ℕ) ≤ s) (h : s + a ≤ N) :
    ssetSub (X.δ i σ) s a h = ssetSub σ (s + 1) a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N + 1⦌ => X.map θ.op σ)
    (subinterval_comp_δ_of_le i hi h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem ssetSub_δ_of_lt {N : ℕ} (σ : X _⦋N + 1⦌) (s a : ℕ) (i : Fin (N + 2))
    (hi : s + a + 1 ≤ (i : ℕ)) (h : s + a ≤ N) :
    ssetSub (X.δ i σ) s a h = ssetSub σ s a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N + 1⦌ => X.map θ.op σ)
    (subinterval_comp_δ_of_lt i hi h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem δ_last_ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a + 1 ≤ N) :
    X.δ (Fin.last (a + 1)) (ssetSub σ s (a + 1) h) = ssetSub σ s a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N⦌ => X.map θ.op σ) (δ_last_comp_subinterval h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem δ_zero_ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a + 1 ≤ N) :
    X.δ 0 (ssetSub σ s (a + 1) h) = ssetSub σ (s + 1) a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N⦌ => X.map θ.op σ) (δ_zero_comp_subinterval h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

/-- The Alexander–Whitney cup product of a `p`-cochain and a `q`-cochain, with values on
`N`-simplices for `N = p + q`: `σ ↦ f (front p-face of σ) * g (back q-face of σ)`. -/
def ssetCupTo (N : ℕ) {p q : ℕ} (hN : p + q = N) :
    SSetCochain X p →ₗ[ℝ] SSetCochain X q →ₗ[ℝ] SSetCochain X N :=
  LinearMap.mk₂ ℝ (fun f g σ => f (ssetSub σ 0 p (by omega)) * g (ssetSub σ p q (by omega)))
    (fun f₁ f₂ g => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun f g₁ g₂ => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

theorem ssetCupTo_apply (N : ℕ) {p q : ℕ} (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) (σ : X _⦋N⦌) :
    ssetCupTo N hN f g σ = f (ssetSub σ 0 p (by omega)) * g (ssetSub σ p q (by omega)) :=
  rfl

/-- **Leibniz rule** for the cup product: `δ (f ∪ g) = δ f ∪ g + (-1)^p f ∪ δ g`. -/
theorem ssetCoboundary_ssetCupTo (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) :
    ssetCoboundary X N (ssetCupTo N hN f g) =
      ssetCupTo (N + 1) (by omega) (ssetCoboundary X p f) g +
        (-1 : ℝ) ^ p • ssetCupTo (N + 1) (by omega) f (ssetCoboundary X q g) := by
  subst hN
  funext σ
  have hL : ssetCoboundary X (p + q) (ssetCupTo (p + q) rfl f g) σ =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          (f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega))) *
            g (ssetSub σ (p + 1) q (by omega))) +
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (k : ℕ)) *
          (f (ssetSub σ 0 p (by omega)) * g (X.δ k.succ (ssetSub σ p (q + 1) (by omega)))) := by
    rw [ssetCoboundary_apply, sum_fin_split (N := p + q + 2) (p + 1) (q + 1) (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have := k.isLt
      rw [ssetCupTo_apply,
        ssetSub_δ_of_eq σ 0 p ⟨k, by omega⟩ k.castSucc (by simp) (by omega),
        ssetSub_δ_of_le σ p q ⟨k, by omega⟩ (by dsimp only; omega) (by omega)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have := k.isLt
      rw [ssetCupTo_apply,
        ssetSub_δ_of_lt σ 0 p ⟨p + 1 + k, by omega⟩ (by dsimp only; omega) (by omega),
        ssetSub_δ_of_eq σ p q ⟨p + 1 + k, by omega⟩ k.succ
          (by simp only [Fin.val_succ]; omega) (by omega)]
  have hR1 : ssetCoboundary X p f (ssetSub σ 0 (p + 1) (by omega)) =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega))) +
        (-1 : ℝ) ^ (p + 1) * f (ssetSub σ 0 p (by omega)) := by
    rw [ssetCoboundary_apply, Fin.sum_univ_castSucc, δ_last_ssetSub σ 0 p (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last]
  have hR2 : ssetCoboundary X q g (ssetSub σ p (q + 1) (by omega)) =
      g (ssetSub σ (p + 1) q (by omega)) +
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) *
          g (X.δ k.succ (ssetSub σ p (q + 1) (by omega))) := by
    rw [ssetCoboundary_apply, Fin.sum_univ_succ, δ_zero_ssetSub σ p q (by omega)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  rw [hL, Pi.add_apply, Pi.smul_apply, ssetCupTo_apply, ssetCupTo_apply, hR1, hR2, smul_eq_mul]
  have h1 : ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
        (f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega))) *
          g (ssetSub σ (p + 1) q (by omega))) =
      (∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega)))) *
        g (ssetSub σ (p + 1) q (by omega)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (k : ℕ)) *
        (f (ssetSub σ 0 p (by omega)) * g (X.δ k.succ (ssetSub σ p (q + 1) (by omega)))) =
      (-1 : ℝ) ^ p * (f (ssetSub σ 0 p (by omega)) *
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) *
          g (X.δ k.succ (ssetSub σ p (q + 1) (by omega)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]
  ring

theorem ssetCupTo_cocycle (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) (hf : ssetCoboundary X p f = 0) (hg : ssetCoboundary X q g = 0) :
    ssetCoboundary X N (ssetCupTo N hN f g) = 0 := by
  rw [ssetCoboundary_ssetCupTo p q N hN, hf, hg]
  simp

theorem ssetCupTo_coboundary_left (p q N : ℕ) (hN : p + q = N) (h : SSetCochain X p)
    (g : SSetCochain X q) (hg : ssetCoboundary X q g = 0) :
    ssetCupTo (N + 1) (by omega) (ssetCoboundary X p h) g =
      ssetCoboundary X N (ssetCupTo N hN h g) := by
  rw [ssetCoboundary_ssetCupTo p q N hN, hg]
  simp

theorem ssetCupTo_coboundary_right (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (hf : ssetCoboundary X p f = 0) (h : SSetCochain X q) :
    ssetCupTo (N + 1) (by omega) f (ssetCoboundary X q h) =
      (-1 : ℝ) ^ p • ssetCoboundary X N (ssetCupTo N hN f h) := by
  rw [ssetCoboundary_ssetCupTo p q N hN, hf, map_zero, LinearMap.zero_apply, zero_add,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The cup product of cocycles, as a bilinear map of the cocycle submodules. -/
def ssetCocycleCup (p q N : ℕ) (hN : p + q = N) :
    (ssetCoboundary X p).ker →ₗ[ℝ] (ssetCoboundary X q).ker →ₗ[ℝ] (ssetCoboundary X N).ker :=
  LinearMap.mk₂ ℝ
    (fun α β => ⟨ssetCupTo N hN (α : SSetCochain X p) (β : SSetCochain X q),
      LinearMap.mem_ker.2 (ssetCupTo_cocycle p q N hN _ _ (LinearMap.mem_ker.1 α.2)
        (LinearMap.mem_ker.1 β.2))⟩)
    (fun α₁ α₂ β => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))
    (fun α β₁ β₂ => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))

theorem ssetCocycleCup_coe (p q N : ℕ) (hN : p + q = N) (α : (ssetCoboundary X p).ker)
    (β : (ssetCoboundary X q).ker) :
    (ssetCocycleCup p q N hN α β : SSetCochain X N) =
      ssetCupTo N hN (α : SSetCochain X p) (β : SSetCochain X q) :=
  rfl

private theorem ssetCocycleCup_class_left (p q N : ℕ) (hN : p + q = N)
    (α : (ssetCoboundary X p).ker) (hα : ssetCocycleClass p α = 0)
    (β : (ssetCoboundary X q).ker) :
    ssetCocycleClass N (ssetCocycleCup p q N hN α β) = 0 := by
  cases p with
  | zero =>
    have hα0 : α = 0 := ssetCocycleClass_zero_injective (hα.trans (map_zero _).symm)
    rw [hα0, map_zero, LinearMap.zero_apply, map_zero]
  | succ p =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff p α 0).1 (by rw [hα, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hβ : ssetCoboundary X q (β : SSetCochain X q) = 0 := LinearMap.mem_ker.1 β.2
    have hα' : (α : SSetCochain X (p + 1)) = ssetCoboundary X p γ := by
      rw [← hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : ssetCocycleCup (p + 1) q (N' + 1) hN α β =
        ⟨ssetCoboundary X N' (ssetCupTo N' (by omega) γ (β : SSetCochain X q)),
          LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [ssetCocycleCup_coe, hα']
      exact ssetCupTo_coboundary_left p q N' (by omega) γ _ hβ
    rw [key]
    exact ssetCocycleClass_coboundary N' _

private theorem ssetCocycleCup_class_right (p q N : ℕ) (hN : p + q = N)
    (α : (ssetCoboundary X p).ker) (β : (ssetCoboundary X q).ker)
    (hβ : ssetCocycleClass q β = 0) :
    ssetCocycleClass N (ssetCocycleCup p q N hN α β) = 0 := by
  cases q with
  | zero =>
    have hβ0 : β = 0 := ssetCocycleClass_zero_injective (hβ.trans (map_zero _).symm)
    rw [hβ0, map_zero, map_zero]
  | succ q =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff q β 0).1 (by rw [hβ, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hα : ssetCoboundary X p (α : SSetCochain X p) = 0 := LinearMap.mem_ker.1 α.2
    have hβ' : (β : SSetCochain X (q + 1)) = ssetCoboundary X q γ := by
      rw [← hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : ssetCocycleCup p (q + 1) (N' + 1) hN α β =
        (-1 : ℝ) ^ p •
          ⟨ssetCoboundary X N' (ssetCupTo N' (by omega) (α : SSetCochain X p) γ),
            LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [ssetCocycleCup_coe, Submodule.coe_smul, hβ']
      exact ssetCupTo_coboundary_right p q N' (by omega) _ hα γ
    rw [key, map_smul, ssetCocycleClass_coboundary, smul_zero]

/-- Descend a bilinear map along two surjective linear maps. -/
private def ssetBilinDescend {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B']
    [Module ℝ B'] [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) :
    A' →ₗ[ℝ] B' →ₗ[ℝ] C :=
  let L1 : (A ⧸ LinearMap.ker πA) →ₗ[ℝ] B →ₗ[ℝ] C :=
    (LinearMap.ker πA).liftQ L fun a ha =>
      LinearMap.mem_ker.2 (LinearMap.ext fun b => h1 a (LinearMap.mem_ker.1 ha) b)
  let L2 : (B ⧸ LinearMap.ker πB) →ₗ[ℝ] (A ⧸ LinearMap.ker πA) →ₗ[ℝ] C :=
    (LinearMap.ker πB).liftQ L1.flip fun b hb =>
      LinearMap.mem_ker.2 (LinearMap.ext fun x => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact h2 b (LinearMap.mem_ker.1 hb) a)
  (L2.flip.compl₂ (πB.quotKerEquivOfSurjective hB).symm.toLinearMap) ∘ₗ
    (πA.quotKerEquivOfSurjective hA).symm.toLinearMap

private theorem ssetBilinDescend_apply {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B']
    [Module ℝ B'] [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) (a : A)
    (b : B) : ssetBilinDescend πA hA πB hB L h1 h2 (πA a) (πB b) = L a b := by
  simp only [ssetBilinDescend, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.flip_apply,
    Submodule.liftQ_apply]

variable (X) in
/-- The cup product on real simplicial cohomology, `H^p × H^q → H^N` for `p + q = N`. -/
def ssetCohomologyCup (p q N : ℕ) (hN : p + q = N) :
    ssetCohomology X p →ₗ[ℝ] ssetCohomology X q →ₗ[ℝ] ssetCohomology X N :=
  ssetBilinDescend (ssetCocycleClass p) (ssetCocycleClass_surjective p)
    (ssetCocycleClass q) (ssetCocycleClass_surjective q)
    ((ssetCocycleCup p q N hN).compr₂ (ssetCocycleClass N))
    (fun α hα β => ssetCocycleCup_class_left p q N hN α hα β)
    (fun β hβ α => ssetCocycleCup_class_right p q N hN α β hβ)

/-- The cup product of the classes of two cocycles is the class of their cup product. -/
theorem ssetCohomologyCup_ssetCocycleClass (p q N : ℕ) (hN : p + q = N)
    (α : (ssetCoboundary X p).ker) (β : (ssetCoboundary X q).ker) :
    ssetCohomologyCup X p q N hN (ssetCocycleClass p α) (ssetCocycleClass q β) =
      ssetCocycleClass N (ssetCocycleCup p q N hN α β) :=
  ssetBilinDescend_apply _ _ _ _ _ _ _ α β

end SSetCup

end IndexTheory.DeRham
