import Continuation.SignatureSmoothHomology.Chains

/-! Real vertex-list chains, the signed boundary and the ordered cone. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

/-- The alternating double sum over faces of faces vanishes, given the face identity. -/
theorem alternating_double_sum_smul {k : ℕ} {N : Type*} [AddCommGroup N] [Module ℝ N]
    (G : Fin (k + 3) → Fin (k + 2) → N)
    (hG : ∀ i j : Fin (k + 2), i ≤ j → G j.succ i = G i.castSucc j) :
    ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) • ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) • G a b
      = 0 := by
  let t : Fin (k + 3) × Fin (k + 2) → N :=
    fun p => (-1 : ℝ) ^ (p.1 : ℕ) • ((-1 : ℝ) ^ (p.2 : ℕ) • G p.1 p.2)
  have hsum : ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) •
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) • G a b = ∑ p, t p := by
    rw [Fintype.sum_prod_type]
    simp only [t, Finset.smul_sum]
  rw [hsum]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter fun p => (p.1 : ℕ) ≤ p.2
  have memS : ∀ p, p ∈ S ↔ (p.1 : ℕ) ≤ p.2 := fun p => by simp [S]
  have memSc : ∀ p, p ∈ Sᶜ ↔ (p.2 : ℕ) < p.1 := fun p => by simp [S]
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, p.1.castLT (lt_of_le_of_lt ((memS p).1 hp) p.2.isLt)))
    (fun q hq => (q.2.castSucc, q.1.pred (Fin.ne_of_val_ne (by
      have := (memSc q).1 hq
      rw [Fin.val_zero]
      omega)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := (memS p).1 hp
    rw [memSc, Fin.val_succ, Fin.val_castLT]
    omega
  · intro q hq
    have := (memSc q).1 hq
    rw [memS, Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p hp
    exact Prod.ext (Fin.castSucc_castLT _ _) (Fin.pred_succ (h := Fin.succ_ne_zero _) _)
  · intro q hq
    exact Prod.ext (by simp) (Fin.castLT_castSucc _ _)
  · rintro ⟨a, b⟩ hp
    have hab : (a : ℕ) ≤ b := (memS _).1 hp
    have hle : a.castLT (lt_of_le_of_lt hab b.isLt) ≤ b := Fin.le_def.2 hab
    simp only [t]
    rw [hG _ _ hle, Fin.castSucc_castLT, Fin.val_succ, Fin.val_castLT, smul_smul, smul_smul,
      ← neg_smul]
    congr 1
    ring

/-! ### Affine chains -/

section AffineChains

variable {F : Type*} {G : Type*}

variable (F) in
/-- Real affine `m`-chains in `F`: finite formal real combinations of ordered vertex lists
of length `m + 1`. -/
abbrev AffChain (m : ℕ) := (Fin (m + 1) → F) →₀ ℝ

/-- Linear maps out of affine chains agree once they agree on single vertex lists. -/
theorem affChain_ext {m : ℕ} {N : Type*} [AddCommGroup N] [Module ℝ N]
    {φ ψ : AffChain F m →ₗ[ℝ] N}
    (h : ∀ v : Fin (m + 1) → F, φ (Finsupp.single v 1) = ψ (Finsupp.single v 1)) : φ = ψ :=
  Finsupp.lhom_ext fun v b => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

variable (F) in
/-- The alternating boundary of affine chains: delete each vertex. -/
def affBoundary (m : ℕ) : AffChain F (m + 1) →ₗ[ℝ] AffChain F m :=
  Finsupp.linearCombination ℝ fun v : Fin (m + 2) → F =>
    ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) (1 : ℝ)

theorem affBoundary_single {m : ℕ} (v : Fin (m + 2) → F) :
    affBoundary F m (Finsupp.single v 1) =
      ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) (1 : ℝ) := by
  rw [affBoundary, Finsupp.linearCombination_single, one_smul]

/-- The cone with a new first vertex `a`. -/
def affCone (a : F) (m : ℕ) : AffChain F m →ₗ[ℝ] AffChain F (m + 1) :=
  Finsupp.lmapDomain ℝ ℝ fun v : Fin (m + 1) → F => (Fin.cons a v : Fin (m + 2) → F)

theorem affCone_single (a : F) {m : ℕ} (v : Fin (m + 1) → F) (r : ℝ) :
    affCone a m (Finsupp.single v r) = Finsupp.single (Fin.cons a v : Fin (m + 2) → F) r := by
  rw [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem cons_comp_succAbove_zero {m : ℕ} (a : F) (v : Fin (m + 1) → F) :
    (Fin.cons a v : Fin (m + 2) → F) ∘ (0 : Fin (m + 2)).succAbove = v := by
  funext j
  simp

theorem cons_comp_succAbove_succ {m : ℕ} (a : F) (v : Fin (m + 1) → F) (j : Fin (m + 1)) :
    (Fin.cons a v : Fin (m + 2) → F) ∘ j.succ.succAbove =
      (Fin.cons a (v ∘ j.succAbove) : Fin (m + 1) → F) := by
  funext x
  refine Fin.cases ?_ (fun l => ?_) x
  · simp
  · simp

/-- The cone identity on a single vertex list in positive degree. -/
theorem affBoundary_affCone_single (a : F) {m : ℕ} (v : Fin (m + 2) → F) :
    affBoundary F (m + 1) (affCone a (m + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - affCone a m (affBoundary F m (Finsupp.single v 1)) := by
  rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ (n := m + 2),
    map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    cons_comp_succAbove_zero, cons_comp_succAbove_succ, map_smul, affCone_single]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg_one, neg_smul]

/-- The cone identity in positive degree: `∂ (a * c) = c - a * ∂ c`. -/
theorem affBoundary_affCone (a : F) {m : ℕ} (c : AffChain F (m + 1)) :
    affBoundary F (m + 1) (affCone a (m + 1) c) = c - affCone a m (affBoundary F m c) := by
  have h : affBoundary F (m + 1) ∘ₗ affCone a (m + 1) =
      LinearMap.id - affCone a m ∘ₗ affBoundary F m :=
    affChain_ext fun v => by
      rw [LinearMap.comp_apply, affBoundary_affCone_single, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply]
  exact LinearMap.congr_fun h c

variable (F) in
/-- The augmentation of affine `0`-chains (sum of coefficients). -/
def affAug : AffChain F 0 →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun _ => (1 : ℝ)

theorem affAug_single (v : Fin 1 → F) (r : ℝ) : affAug F (Finsupp.single v r) = r := by
  rw [affAug, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem affAug_affBoundary (c : AffChain F 1) : affAug F (affBoundary F 0 c) = 0 := by
  have h : affAug F ∘ₗ affBoundary F 0 = 0 :=
    affChain_ext fun v => by
      rw [LinearMap.comp_apply, affBoundary_single, map_sum, Fin.sum_univ_two]
      simp [affAug_single]
  exact LinearMap.congr_fun h c

/-- The cone identity in degree zero: `∂ (a * c) = c - ε(c) [a]`. -/
theorem affBoundary_affCone_zero (a : F) (c : AffChain F 0) :
    affBoundary F 0 (affCone a 0 c) = c - affAug F c • Finsupp.single (fun _ => a) 1 := by
  have h : affBoundary F 0 ∘ₗ affCone a 0 =
      LinearMap.id - LinearMap.smulRight (affAug F) (Finsupp.single (fun _ => a) 1) :=
    affChain_ext fun v => by
      have h1 : (Fin.cons a v : Fin 2 → F) ∘ (1 : Fin 2).succAbove = fun _ => a := by
        funext x
        fin_cases x
        rfl
      rw [LinearMap.comp_apply, affCone_single, affBoundary_single, Fin.sum_univ_two,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, affAug_single,
        cons_comp_succAbove_zero, h1]
      simp [sub_eq_add_neg]
  exact LinearMap.congr_fun h c

/-- `∂ ∘ ∂ = 0` on affine chains. -/
theorem affBoundary_affBoundary {m : ℕ} (c : AffChain F (m + 2)) :
    affBoundary F m (affBoundary F (m + 1) c) = 0 := by
  have h : affBoundary F m ∘ₗ affBoundary F (m + 1) = 0 :=
    affChain_ext fun v => by
      rw [LinearMap.comp_apply, affBoundary_single, map_sum, LinearMap.zero_apply]
      simp only [map_smul, affBoundary_single]
      refine alternating_double_sum_smul
        (fun a b => Finsupp.single ((v ∘ a.succAbove) ∘ b.succAbove) (1 : ℝ)) ?_
      intro i j hij
      congr 1
      funext x
      simp only [Function.comp_apply]
      rw [succAbove_succ_succAbove hij]
  exact LinearMap.congr_fun h c

/-- Push affine chains forward along a map of vertex spaces. -/
def affMap (L : F → G) (m : ℕ) : AffChain F m →ₗ[ℝ] AffChain G m :=
  Finsupp.lmapDomain ℝ ℝ fun v : Fin (m + 1) → F => L ∘ v

theorem affMap_single (L : F → G) {m : ℕ} (v : Fin (m + 1) → F) (r : ℝ) :
    affMap L m (Finsupp.single v r) = Finsupp.single (L ∘ v) r := by
  rw [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem affMap_affBoundary (L : F → G) {m : ℕ} (c : AffChain F (m + 1)) :
    affMap L m (affBoundary F m c) = affBoundary G m (affMap L (m + 1) c) := by
  have h : affMap L m ∘ₗ affBoundary F m = affBoundary G m ∘ₗ affMap L (m + 1) :=
    affChain_ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, affBoundary_single, affMap_single,
        affBoundary_single, map_sum]
      simp only [map_smul, affMap_single]
      rfl
  exact LinearMap.congr_fun h c

theorem affMap_affCone (L : F → G) (a : F) {m : ℕ} (c : AffChain F m) :
    affMap L (m + 1) (affCone a m c) = affCone (L a) m (affMap L m c) := by
  have h : affMap L (m + 1) ∘ₗ affCone a m = affCone (L a) m ∘ₗ affMap L m :=
    affChain_ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, affCone_single, affMap_single,
        affMap_single, affCone_single, Fin.comp_cons]
  exact LinearMap.congr_fun h c

end AffineChains

end IndexTheory.DeRham
