import IndexTheory.DeRham.SmoothSingularCochains
import IndexTheory.DeRham.Barycentric
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.BarycenterBounds

/-! # Barycentric subdivision of smooth singular cochains and small cochains

* affine chains (real combinations of vertex lists) with boundary, cone, barycentric
  subdivision `affSd`, the subdivision homotopy `affHt`, and their identities;
* smooth simplices `σ.affComp w` obtained by precomposing with the affine map of a vertex list
  in the model simplex, and evaluation `chainEval` of smooth cochains on affine chains;
* the subdivision operator `smoothSd` on smooth cochains, commuting with `δ`, and the homotopy
  `smoothHt` with `δ H + H δ = 1 - Sd`; subdivision induces the identity on cohomology;
* mesh estimates: iterated subdivision makes every smooth simplex `U`-small;
* cochains vanishing on `U`-small simplices form an acyclic complex; consequently restriction to
  `U`-small simplices is injective and surjective on cohomology.
-/

noncomputable section
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### A general alternating double sum -/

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

section Barycentric

variable [AddCommGroup F] [Module ℝ F]

/-- The barycenter of a vertex list. -/
def affBary {m : ℕ} (v : Fin (m + 1) → F) : F :=
  ∑ i, ((m : ℝ) + 1)⁻¹ • v i

variable (F) in
/-- Barycentric subdivision of affine chains: the cone from the barycenter over the subdivided
boundary. -/
def affSd : (m : ℕ) → AffChain F m →ₗ[ℝ] AffChain F m
  | 0 => LinearMap.id
  | m + 1 => Finsupp.linearCombination ℝ fun v : Fin (m + 2) → F =>
      affCone (affBary v) m (affSd m (affBoundary F m (Finsupp.single v 1)))

theorem affSd_zero (c : AffChain F 0) : affSd F 0 c = c :=
  rfl

theorem affSd_succ_single {m : ℕ} (v : Fin (m + 2) → F) :
    affSd F (m + 1) (Finsupp.single v 1) =
      affCone (affBary v) m (affSd F m (affBoundary F m (Finsupp.single v 1))) := by
  simp only [affSd, Finsupp.linearCombination_single, one_smul]

/-- Subdivision commutes with the boundary. -/
theorem affBoundary_affSd : ∀ (m : ℕ) (c : AffChain F (m + 1)),
    affBoundary F m (affSd F (m + 1) c) = affSd F m (affBoundary F m c)
  | 0, c => by
    have h : affBoundary F 0 ∘ₗ affSd F 1 = affSd F 0 ∘ₗ affBoundary F 0 :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affSd_succ_single,
          affBoundary_affCone_zero, affSd_zero, affAug_affBoundary, zero_smul,
          sub_zero]
    exact LinearMap.congr_fun h c
  | m + 1, c => by
    have h : affBoundary F (m + 1) ∘ₗ affSd F (m + 2) = affSd F (m + 1) ∘ₗ affBoundary F (m + 1) :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affSd_succ_single, affBoundary_affCone,
          affBoundary_affSd m, affBoundary_affBoundary, map_zero, map_zero, sub_zero]
    exact LinearMap.congr_fun h c

variable (F) in
/-- The subdivision homotopy: the cone from the barycenter over
`σ - Sd σ - T (∂ σ)`. -/
def affHt : (m : ℕ) → AffChain F m →ₗ[ℝ] AffChain F (m + 1)
  | 0 => 0
  | m + 1 => Finsupp.linearCombination ℝ fun v : Fin (m + 2) → F =>
      affCone (affBary v) (m + 1) (Finsupp.single v 1 - affSd F (m + 1) (Finsupp.single v 1) -
        affHt m (affBoundary F m (Finsupp.single v 1)))

theorem affHt_zero (c : AffChain F 0) : affHt F 0 c = 0 :=
  rfl

theorem affHt_succ_single {m : ℕ} (v : Fin (m + 2) → F) :
    affHt F (m + 1) (Finsupp.single v 1) =
      affCone (affBary v) (m + 1) (Finsupp.single v 1 - affSd F (m + 1) (Finsupp.single v 1) -
        affHt F m (affBoundary F m (Finsupp.single v 1))) := by
  simp only [affHt, Finsupp.linearCombination_single, one_smul]

/-- The homotopy identity `∂ T + T ∂ = 1 - Sd` in positive degree. -/
theorem affBoundary_affHt : ∀ (m : ℕ) (c : AffChain F (m + 1)),
    affBoundary F (m + 1) (affHt F (m + 1) c) =
      c - affSd F (m + 1) c - affHt F m (affBoundary F m c)
  | 0, c => by
    have h : affBoundary F 1 ∘ₗ affHt F 1 =
        LinearMap.id - affSd F 1 - affHt F 0 ∘ₗ affBoundary F 0 :=
      affChain_ext fun v => by
        have hx : affBoundary F 0 (Finsupp.single v 1 - affSd F 1 (Finsupp.single v 1) -
            affHt F 0 (affBoundary F 0 (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, affBoundary_affSd 0, affSd_zero, affHt_zero, map_zero, sub_self,
            sub_zero]
        rw [LinearMap.comp_apply, affHt_succ_single, affBoundary_affCone, hx, map_zero, sub_zero]
        rfl
    exact LinearMap.congr_fun h c
  | m + 1, c => by
    have h : affBoundary F (m + 2) ∘ₗ affHt F (m + 2) =
        LinearMap.id - affSd F (m + 2) - affHt F (m + 1) ∘ₗ affBoundary F (m + 1) :=
      affChain_ext fun v => by
        have hx : affBoundary F (m + 1) (Finsupp.single v 1 - affSd F (m + 2) (Finsupp.single v 1) -
            affHt F (m + 1) (affBoundary F (m + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, affBoundary_affSd (m + 1), affBoundary_affHt m,
            affBoundary_affBoundary, map_zero, sub_zero, sub_self]
        rw [LinearMap.comp_apply, affHt_succ_single, affBoundary_affCone, hx, map_zero, sub_zero]
        rfl
    exact LinearMap.congr_fun h c

/-! ### Naturality under maps preserving barycenters -/

variable [AddCommGroup G] [Module ℝ G]

/-- Subdivision is natural under maps preserving barycenters. -/
theorem affMap_affSd (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) :
    ∀ (m : ℕ) (c : AffChain F m), affMap L m (affSd F m c) = affSd G m (affMap L m c)
  | 0, c => rfl
  | m + 1, c => by
    have h : affMap L (m + 1) ∘ₗ affSd F (m + 1) = affSd G (m + 1) ∘ₗ affMap L (m + 1) :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affSd_succ_single, affMap_affCone,
          affMap_affSd L hL m, affMap_affBoundary, affMap_single, affSd_succ_single, hL]
    exact LinearMap.congr_fun h c

/-- The subdivision homotopy is natural under maps preserving barycenters. -/
theorem affMap_affHt (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) :
    ∀ (m : ℕ) (c : AffChain F m), affMap L (m + 1) (affHt F m c) = affHt G m (affMap L m c)
  | 0, c => by
    rw [affHt_zero, affHt_zero, map_zero]
  | m + 1, c => by
    have h : affMap L (m + 2) ∘ₗ affHt F (m + 1) = affHt G (m + 1) ∘ₗ affMap L (m + 1) :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affHt_succ_single, affMap_affCone,
          affMap_single, affHt_succ_single, hL]
        congr 1
        simp only [map_sub, affMap_single, affMap_affSd L hL, affMap_affHt L hL m,
          affMap_affBoundary]
    exact LinearMap.congr_fun h c

end Barycentric

end AffineChains
/-! ### Affine maps of the model simplex given by vertex lists -/

/-- Barycentric coordinates are affine. -/
theorem baryCoord_affComb {m n : ℕ} (t : Fin (n + 1) → ℝ) (ht : ∑ j, t j = 1)
    (v : Fin (n + 1) → Fin m → ℝ) :
    baryCoord (∑ j, t j • v j) = ∑ j, t j • baryCoord (v j) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [baryCoord, Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht, Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp only [baryCoord, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply]

section AffVert

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The affine map `ℝ^m → F` sending the vertices `0, e₀, …, e_{m-1}` of the model simplex to
the vertex list `w`. -/
def affVert {m : ℕ} (w : Fin (m + 1) → F) (x : Fin m → ℝ) : F :=
  ∑ i, baryCoord x i • w i

theorem affVert_affComb {m n : ℕ} (w : Fin (m + 1) → F) (t : Fin (n + 1) → ℝ)
    (ht : ∑ j, t j = 1) (v : Fin (n + 1) → Fin m → ℝ) :
    affVert w (∑ j, t j • v j) = ∑ j, t j • affVert w (v j) := by
  unfold affVert
  rw [baryCoord_affComb t ht]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]

theorem affVert_affBary {m n : ℕ} (w : Fin (m + 1) → F) (v : Fin (n + 1) → Fin m → ℝ) :
    affVert w (affBary v) = affBary (affVert w ∘ v) := by
  unfold affBary
  rw [affVert_affComb w _ _ v]
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

theorem affVert_affVert {k m : ℕ} (u : Fin (k + 1) → F) (w : Fin (m + 1) → Fin k → ℝ)
    (x : Fin m → ℝ) : affVert u (affVert w x) = affVert (affVert u ∘ w) x := by
  change affVert u (∑ i, baryCoord x i • w i) = _
  rw [affVert_affComb u _ (sum_baryCoord x)]
  rfl

theorem affVert_faceMap {m : ℕ} (w : Fin (m + 2) → F) (i : Fin (m + 2)) (y : Fin m → ℝ) :
    affVert w (faceMap i y) = affVert (w ∘ i.succAbove) y := by
  unfold affVert
  rw [baryCoord_faceMap, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_smul,
    zero_add]
  simp only [Fin.insertNth_apply_succAbove, Function.comp_apply]

end AffVert

/-- The standard vertex list `0, e₀, …, e_{k-1}` of the model simplex in `ℝ^k`. -/
def stdVert (k : ℕ) : Fin (k + 1) → Fin k → ℝ :=
  Fin.cons 0 fun j => Pi.single j 1

theorem affVert_stdVert {k : ℕ} (x : Fin k → ℝ) : affVert (stdVert k) x = x := by
  unfold affVert
  rw [Fin.sum_univ_succ]
  funext l
  simp [stdVert, baryCoord, Finset.sum_apply, Pi.single_apply]

theorem faceMap_eq_affVert {k : ℕ} (i : Fin (k + 2)) :
    (faceMap i : (Fin k → ℝ) → Fin (k + 1) → ℝ) = affVert (stdVert (k + 1) ∘ i.succAbove) := by
  funext y
  rw [← affVert_faceMap, affVert_stdVert]

theorem faceMap_affBary {k n : ℕ} (i : Fin (k + 2)) (v : Fin (n + 1) → Fin k → ℝ) :
    faceMap i (affBary v) = affBary (faceMap i ∘ v) := by
  rw [faceMap_eq_affVert, affVert_affBary]

theorem baryCoord_stdVert {k : ℕ} (i : Fin (k + 1)) :
    baryCoord (stdVert k i) = Pi.single i 1 := by
  funext l
  refine Fin.cases ?_ (fun j => ?_) i <;> refine Fin.cases ?_ (fun l' => ?_) l <;>
    simp [baryCoord, stdVert, Pi.single_apply]

theorem affVert_stdVert_apply {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (w : Fin (k + 1) → F) (i : Fin (k + 1)) : affVert w (stdVert k i) = w i := by
  unfold affVert
  rw [baryCoord_stdVert]
  simp [Pi.single_apply]

theorem faceMap_comp_stdVert {k : ℕ} (i : Fin (k + 2)) :
    faceMap i ∘ stdVert k = stdVert (k + 1) ∘ i.succAbove := by
  funext m
  rw [Function.comp_apply, faceMap_eq_affVert, affVert_stdVert_apply]

theorem baryCoord_contDiff {k : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (baryCoord : (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [baryCoord, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ ℝ m)
  · simp only [baryCoord, Fin.cons_succ]
    exact contDiff_apply ℝ ℝ j

theorem contDiff_affVert {k m : ℕ} {n : WithTop ℕ∞} (w : Fin (m + 1) → Fin k → ℝ) :
    ContDiff ℝ n (affVert w) :=
  ContDiff.sum fun i _ => ((contDiff_pi.1 baryCoord_contDiff) i).smul contDiff_const

theorem stdVert_mem_stdSimplexAff (k : ℕ) (j : Fin (k + 1)) : stdVert k j ∈ stdSimplexAff k := by
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [stdVert, Fin.cons_zero]
    exact zero_mem_stdSimplexAff k
  · rw [stdVert, Fin.cons_succ]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · simp

theorem stdSimplexAff_convex (k : ℕ) : Convex ℝ (stdSimplexAff k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

theorem baryCoord_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ stdSimplexAff m) (i : Fin (m + 1)) :
    0 ≤ baryCoord y i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [baryCoord, Fin.cons_zero, sub_nonneg]
    exact hy.2
  · rw [baryCoord, Fin.cons_succ]
    exact hy.1 j

theorem affVert_mem_convexHull {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (w : Fin (m + 1) → F) {y : Fin m → ℝ} (hy : y ∈ stdSimplexAff m) :
    affVert w y ∈ convexHull ℝ (Set.range w) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => baryCoord_nonneg hy i) (by
      rw [sum_baryCoord]) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem mapsTo_affVert {k m : ℕ} {w : Fin (m + 1) → Fin k → ℝ}
    (hw : ∀ j, w j ∈ stdSimplexAff k) :
    Set.MapsTo (affVert w) (stdSimplexAff m) (stdSimplexAff k) := fun _ hy =>
  convexHull_min (Set.range_subset_iff.2 hw) (stdSimplexAff_convex k) (affVert_mem_convexHull w hy)

variable (F : Type*) [AddCommGroup F] [Module ℝ F] in
/-- Iterated barycentric subdivision of affine chains. -/
def affSdIter (m : ℕ) : ℕ → AffChain F m →ₗ[ℝ] AffChain F m
  | 0 => LinearMap.id
  | r + 1 => affSdIter m r ∘ₗ affSd F m

/-! ### Mesh of iterated subdivisions -/

/-- A linear map sends chains supported on `s` into `T` once it sends the single vertex lists of
`s` into `T`. -/
theorem map_mem_of_mem_supported {F : Type*} {m : ℕ} {N : Type*} [AddCommGroup N] [Module ℝ N]
    (φ : AffChain F m →ₗ[ℝ] N) {T : Submodule ℝ N} {s : Set (Fin (m + 1) → F)}
    (h : ∀ w ∈ s, φ (Finsupp.single w 1) ∈ T) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ s) : φ c ∈ T := by
  rw [Finsupp.supported_eq_span_single] at hc
  have hle : Submodule.span ℝ ((fun w => Finsupp.single w (1 : ℝ)) '' s) ≤ T.comap φ :=
    Submodule.span_le.2 (by
      rintro _ ⟨w, hw, rfl⟩
      exact h w hw)
  exact hle hc

theorem div_succ_le_div_succ (m : ℕ) :
    (m : ℝ) / (m + 1) ≤ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

section Mesh

variable {F : Type*} [NormedAddCommGroup F]

/-- Vertex lists with all vertices in `A` and vertex diameter at most `δ`. -/
def meshSet (m : ℕ) (A : Set F) (δ : ℝ) : Set (Fin (m + 1) → F) :=
  {w | (∀ j, w j ∈ A) ∧ Metric.diam (Set.range w) ≤ δ}

theorem meshSet_mono {m : ℕ} {A B : Set F} {δ ε : ℝ} (hAB : A ⊆ B) (hδε : δ ≤ ε) :
    meshSet m A δ ⊆ meshSet m B ε :=
  fun _ hw => ⟨fun j => hAB (hw.1 j), hw.2.trans hδε⟩

variable [NormedSpace ℝ F]

theorem affBary_eq_affineSimplexBarycenter {m : ℕ} (v : Fin (m + 1) → F) :
    affBary v = DifferentialGeometry.Topology.affineSimplexBarycenter m v := by
  have h := DifferentialGeometry.Topology.affineSimplexBarycenter_sub m v 0
  simp only [sub_zero] at h
  rw [affBary, ← Finset.smul_sum, h]

/-- One barycentric subdivision of a vertex list: every new vertex list lies in the convex hull
of the old one and has diameter at most `m/(m+1)` times the old diameter. -/
theorem affSd_single_mem_supported : ∀ (m : ℕ) (v : Fin (m + 1) → F),
    affSd F m (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ
      (meshSet m (convexHull ℝ (Set.range v)) ((m : ℝ) / (m + 1) * Metric.diam (Set.range v)))
  | 0, v => by
    rw [affSd_zero]
    refine Finsupp.single_mem_supported ℝ _ ⟨fun j => subset_convexHull ℝ _ ⟨j, rfl⟩, ?_⟩
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Metric.diam_subsingleton (Set.subsingleton_range v)]
    simp
  | m + 1, v => by
    have hbd : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isBounded
    have hD0 : 0 ≤ Metric.diam (Set.range v) := Metric.diam_nonneg
    have h1 : affSd F m (affBoundary F m (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ
        (meshSet m (convexHull ℝ (Set.range v)) ((m : ℝ) / (m + 1) * Metric.diam (Set.range v))) := by
      rw [affBoundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Finsupp.supported_mono (meshSet_mono ?_ ?_)
        (affSd_single_mem_supported m (v ∘ i.succAbove))
      · exact convexHull_mono (Set.range_comp_subset_range _ _)
      · exact mul_le_mul_of_nonneg_left
          (Metric.diam_mono (Set.range_comp_subset_range _ _) hbd) (by positivity)
    rw [affSd_succ_single]
    refine map_mem_of_mem_supported (affCone (affBary v) m) (fun w hw => ?_) h1
    rw [affCone_single]
    have hbar : ∀ l, dist (affBary v) (w l) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) * Metric.diam (Set.range v) := fun l => by
      rw [affBary_eq_affineSimplexBarycenter]
      exact DifferentialGeometry.Topology.affineSimplexBarycenter_dist_convexHull (m + 1) v
        (hw.1 l)
    have hwb : Bornology.IsBounded (Set.range w) := (Set.finite_range w).isBounded
    have hww : ∀ j l, dist (w j) (w l) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1) * Metric.diam (Set.range v) := fun j l =>
      (Metric.dist_le_diam_of_mem hwb ⟨j, rfl⟩ ⟨l, rfl⟩).trans
        (hw.2.trans (mul_le_mul_of_nonneg_right (div_succ_le_div_succ m) hD0))
    refine Finsupp.single_mem_supported ℝ _ ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_zero, affBary_eq_affineSimplexBarycenter]
        exact DifferentialGeometry.Topology.affineSimplexBarycenter_mem (m + 1) v
          (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩)
      · rw [Fin.cons_succ]
        exact hw.1 l
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (by positivity) hD0) ?_
      rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩
      refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun l' => ?_) l
      · rw [Fin.cons_zero, dist_self]
        exact mul_nonneg (by positivity) hD0
      · rw [Fin.cons_zero, Fin.cons_succ]
        exact hbar l'
      · rw [Fin.cons_zero, Fin.cons_succ, dist_comm]
        exact hbar j'
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hww j' l'

/-- Subdivision shrinks the mesh of every chain carried by a convex set. -/
theorem affSd_mem_supported {m : ℕ} {A : Set F} (hA : Convex ℝ A) {δ : ℝ}
    {c : AffChain F m} (hc : c ∈ Finsupp.supported ℝ ℝ (meshSet m A δ)) :
    affSd F m c ∈ Finsupp.supported ℝ ℝ (meshSet m A ((m : ℝ) / (m + 1) * δ)) :=
  map_mem_of_mem_supported (affSd F m) (fun w hw =>
    Finsupp.supported_mono (meshSet_mono (convexHull_min (Set.range_subset_iff.2 hw.1) hA)
      (mul_le_mul_of_nonneg_left hw.2 (by positivity))) (affSd_single_mem_supported m w)) hc

/-- Iterated subdivision shrinks the mesh geometrically. -/
theorem affSdIter_mem_supported {m : ℕ} {A : Set F} (hA : Convex ℝ A) (r : ℕ) :
    ∀ {δ : ℝ} {c : AffChain F m}, c ∈ Finsupp.supported ℝ ℝ (meshSet m A δ) →
      affSdIter F m r c ∈ Finsupp.supported ℝ ℝ (meshSet m A (((m : ℝ) / (m + 1)) ^ r * δ)) := by
  induction r with
  | zero =>
    intro δ c hc
    rw [pow_zero, one_mul]
    exact hc
  | succ r ih =>
    intro δ c hc
    have h := ih (affSd_mem_supported hA hc)
    rw [← mul_assoc, ← pow_succ] at h
    exact h

end Mesh
/-! ### Barycentric coordinates of vertex lists -/

/-- Drop the zeroth barycentric coordinate (inverse of `baryCoord`). -/
def baryTail {m : ℕ} (p : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  Fin.tail p

theorem tail_baryCoord {m : ℕ} (x : Fin m → ℝ) : baryTail (baryCoord x) = x := by
  simp [baryTail, baryCoord]

theorem continuous_baryTail {m : ℕ} : Continuous (baryTail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
  continuous_pi fun _ => continuous_apply _

theorem baryCoord_affBary {k n : ℕ} (v : Fin (n + 1) → Fin k → ℝ) :
    baryCoord (affBary v) = affBary (baryCoord ∘ v) := by
  unfold affBary
  rw [baryCoord_affComb _ _ v]
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

theorem baryCoord_affVert {k m : ℕ} (w : Fin (m + 1) → Fin k → ℝ) (y : Fin m → ℝ) :
    baryCoord (affVert w y) = affVert (baryCoord ∘ w) y :=
  baryCoord_affComb _ (sum_baryCoord y) w

theorem affMap_affSdIter {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) (m r : ℕ)
    (c : AffChain F m) : affMap L m (affSdIter F m r c) = affSdIter G m r (affMap L m c) := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    simp only [affSdIter, LinearMap.comp_apply]
    rw [ih, affMap_affSd L hL]

/-! ### Affine images of convex hulls and the barycentric standard simplex -/

theorem image_convexHull_subset {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G]
    [Module ℝ G] (L : F → G)
    (hL : ∀ (x y : F) (a b : ℝ), a + b = 1 → L (a • x + b • y) = a • L x + b • L y)
    (s : Set F) : L '' convexHull ℝ s ⊆ convexHull ℝ (L '' s) := by
  have hconv : Convex ℝ (L ⁻¹' convexHull ℝ (L '' s)) := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_preimage, hL x y a b hab]
    exact convex_convexHull ℝ _ hx hy ha hb hab
  have hsub : s ⊆ L ⁻¹' convexHull ℝ (L '' s) :=
    fun y hy => subset_convexHull ℝ (L '' s) (Set.mem_image_of_mem L hy)
  rintro _ ⟨x, hx, rfl⟩
  exact convexHull_min hsub hconv hx

theorem affVert_two {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} (w : Fin (m + 1) → F)
    (x y : Fin m → ℝ) (a b : ℝ) (hab : a + b = 1) :
    affVert w (a • x + b • y) = a • affVert w x + b • affVert w y := by
  have h := affVert_affComb w ![a, b] (by simp [Fin.sum_univ_two, hab]) ![x, y]
  simpa [Fin.sum_univ_two] using h

theorem baryCoord_two {m : ℕ} (x y : Fin m → ℝ) (a b : ℝ) (hab : a + b = 1) :
    baryCoord (a • x + b • y) = a • baryCoord x + b • baryCoord y := by
  have h := baryCoord_affComb ![a, b] (by simp [Fin.sum_univ_two, hab]) ![x, y]
  simpa [Fin.sum_univ_two] using h

/-- The standard simplex in barycentric coordinates. -/
def stdBary (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem convex_stdBary (n : ℕ) : Convex ℝ (stdBary n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

theorem le_one_of_mem_stdBary {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ stdBary n) (i : Fin n) :
    p i ≤ 1 := by
  have h := Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ i)
  rw [hp.2] at h
  exact h

theorem isCompact_stdBary (n : ℕ) : IsCompact (stdBary n) := by
  have hcl : IsClosed (stdBary n) := by
    have h : stdBary n = (⋂ i, {p : Fin n → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp [stdBary]
    rw [h]
    exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hcl ?_
  intro p hp
  exact ⟨fun i => hp.1 i, fun i => le_one_of_mem_stdBary hp i⟩

theorem single_mem_stdBary {n : ℕ} (j : Fin n) : (Pi.single j 1 : Fin n → ℝ) ∈ stdBary n := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Pi.single_apply]
    split_ifs <;> norm_num
  · simp

theorem dist_le_one_of_mem_stdBary {n : ℕ} {p q : Fin n → ℝ}
    (hp : p ∈ stdBary n) (hq : q ∈ stdBary n) : dist p q ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
  have hp1 := le_one_of_mem_stdBary hp i
  have hq1 := le_one_of_mem_stdBary hq i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hp.1 i, hq.1 i]

theorem diam_range_le_one {n m : ℕ} (v : Fin (m + 1) → Fin n → ℝ)
    (hv : ∀ j, v j ∈ stdBary n) : Metric.diam (Set.range v) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩
  exact dist_le_one_of_mem_stdBary (hv j) (hv l)

theorem insertNth_zero_mem_stdBary {k : ℕ} (i : Fin (k + 2)) {p : Fin (k + 1) → ℝ}
    (hp : p ∈ stdBary (k + 1)) :
    (Fin.insertNth i 0 p : Fin (k + 2) → ℝ) ∈ stdBary (k + 2) := by
  refine ⟨fun j => ?_, ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
    · rw [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
      exact hp.1 j'
  · rw [Fin.sum_insertNth, zero_add, hp.2]

theorem isometry_insertNth_zero {k : ℕ} (i : Fin (k + 2)) :
    Isometry (fun p : Fin (k + 1) → ℝ => (Fin.insertNth i 0 p : Fin (k + 2) → ℝ)) :=
  Isometry.of_dist_eq fun p q => by
    rw [Fin.dist_insertNth_insertNth, dist_self, max_eq_right dist_nonneg]

/-- Every vertex list occurring in an iterated subdivision of the model simplex has its vertices
in the model simplex and barycentric (sup-metric) diameter at most `(k/(k+1))^r`. -/
theorem baryCoord_mem_meshSet_of_mem_support {k r : ℕ} {w : Fin (k + 1) → Fin k → ℝ}
    (hw : w ∈ (affSdIter (Fin k → ℝ) k r (Finsupp.single (stdVert k) 1)).support) :
    baryCoord ∘ w ∈ meshSet k (stdBary (k + 1)) (((k : ℝ) / (k + 1)) ^ r) := by
  classical
  have hvert : ∀ j, (baryCoord ∘ stdVert k) j ∈ stdBary (k + 1) := fun j => by
    rw [Function.comp_apply, baryCoord_stdVert]
    exact single_mem_stdBary j
  have hV : Finsupp.single (baryCoord ∘ stdVert k) (1 : ℝ) ∈ Finsupp.supported ℝ ℝ
      (meshSet k (stdBary (k + 1)) 1) :=
    Finsupp.single_mem_supported ℝ _ ⟨hvert, diam_range_le_one _ hvert⟩
  have h := affSdIter_mem_supported (convex_stdBary _) r hV
  rw [mul_one, ← affMap_single, ← affMap_affSdIter _ (fun n v => baryCoord_affBary v), affMap,
    Finsupp.lmapDomain_apply, Finsupp.mem_supported,
    Finsupp.mapDomain_support_of_injective] at h
  · exact h (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
  · intro a b hab
    funext j
    exact baryCoord_injective (congrFun hab j)

/-! ### Carriers of subdivision and of the homotopy -/

/-- Vertex lists with all vertices in `A`. -/
def carrierSet {F : Type*} (m : ℕ) (A : Set F) : Set (Fin (m + 1) → F) :=
  {w | ∀ j, w j ∈ A}

theorem affSd_single_mem_carrier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ)
    (v : Fin (m + 1) → F) :
    affSd F m (Finsupp.single v 1) ∈
      Finsupp.supported ℝ ℝ (carrierSet m (convexHull ℝ (Set.range v))) :=
  Finsupp.supported_mono (fun _ hw => hw.1) (affSd_single_mem_supported m v)

/-- The subdivision homotopy of a vertex list is carried by the convex hull of its vertices. -/
theorem affHt_single_mem_carrier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (m : ℕ) (v : Fin (m + 1) → F), affHt F m (Finsupp.single v 1) ∈
      Finsupp.supported ℝ ℝ (carrierSet (m + 1) (convexHull ℝ (Set.range v)))
  | 0, v => by
    rw [affHt_zero]
    exact Submodule.zero_mem _
  | m + 1, v => by
    have hbd : Finsupp.single v (1 : ℝ) ∈
        Finsupp.supported ℝ ℝ (carrierSet (m + 1) (convexHull ℝ (Set.range v))) :=
      Finsupp.single_mem_supported ℝ _ fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
    have hT : affHt F m (affBoundary F m (Finsupp.single v 1)) ∈
        Finsupp.supported ℝ ℝ (carrierSet (m + 1) (convexHull ℝ (Set.range v))) := by
      rw [affBoundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hsub : carrierSet (m + 1) (convexHull ℝ (Set.range (v ∘ i.succAbove))) ⊆
          carrierSet (m + 1) (convexHull ℝ (Set.range v)) :=
        fun w hw j => convexHull_mono (Set.range_comp_subset_range _ _) (hw j)
      exact Finsupp.supported_mono hsub (affHt_single_mem_carrier m (v ∘ i.succAbove))
    have hx := Submodule.sub_mem _ (Submodule.sub_mem _ hbd (affSd_single_mem_carrier (m + 1) v)) hT
    rw [affHt_succ_single]
    refine map_mem_of_mem_supported (affCone (affBary v) (m + 1)) (fun w hw => ?_) hx
    rw [affCone_single]
    refine Finsupp.single_mem_supported ℝ _ fun j => ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Fin.cons_zero, affBary_eq_affineSimplexBarycenter]
      exact DifferentialGeometry.Topology.affineSimplexBarycenter_mem (m + 1) v
        (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩)
    · rw [Fin.cons_succ]
      exact hw l

/-! ### The chain homotopy `D_r` between the identity and `Sd^r` -/

section ChainHomotopy

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem affSd_affSdIter (m i : ℕ) (c : AffChain F m) :
    affSd F m (affSdIter F m i c) = affSdIter F m (i + 1) c := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    change affSd F m (affSdIter F m i (affSd F m c)) = affSdIter F m (i + 1) (affSd F m c)
    exact ih (affSd F m c)

theorem affBoundary_affSdIter (m i : ℕ) (c : AffChain F (m + 1)) :
    affBoundary F m (affSdIter F (m + 1) i c) = affSdIter F m i (affBoundary F m c) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    change affBoundary F m (affSdIter F (m + 1) i (affSd F (m + 1) c)) =
      affSdIter F m i (affSd F m (affBoundary F m c))
    rw [ih, affBoundary_affSd]

variable (F) in
/-- `D_r = ∑_{i < r} T ∘ Sd^i`, a chain homotopy between the identity and `Sd^r`. -/
def affD (m r : ℕ) : AffChain F m →ₗ[ℝ] AffChain F (m + 1) :=
  ∑ i ∈ Finset.range r, affHt F m ∘ₗ affSdIter F m i

theorem affD_apply (m r : ℕ) (c : AffChain F m) :
    affD F m r c = ∑ i ∈ Finset.range r, affHt F m (affSdIter F m i c) := by
  rw [affD, LinearMap.sum_apply]
  rfl

theorem affD_zero_right (m : ℕ) (c : AffChain F m) : affD F m 0 c = 0 := by
  rw [affD_apply, Finset.sum_range_zero]

/-- The chain homotopy identity `∂ D_r + D_r ∂ = 1 - Sd^r`. -/
theorem affBoundary_affD (m r : ℕ) (c : AffChain F (m + 1)) :
    affBoundary F (m + 1) (affD F (m + 1) r c) + affD F m r (affBoundary F m c) =
      c - affSdIter F (m + 1) r c := by
  rw [affD_apply, affD_apply, map_sum, ← Finset.sum_add_distrib]
  have h : ∀ i ∈ Finset.range r,
      affBoundary F (m + 1) (affHt F (m + 1) (affSdIter F (m + 1) i c)) +
        affHt F m (affSdIter F m i (affBoundary F m c)) =
      affSdIter F (m + 1) i c - affSdIter F (m + 1) (i + 1) c := fun i _ => by
    rw [affBoundary_affHt, affBoundary_affSdIter, affSd_affSdIter]
    abel
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub' (fun i => affSdIter F (m + 1) i c)]
  rfl

theorem affD_sub (m : ℕ) {r' r : ℕ} (h : r' ≤ r) (c : AffChain F m) :
    affD F m r c - affD F m r' c =
      ∑ i ∈ Finset.Ico r' r, affHt F m (affSdIter F m i c) := by
  rw [affD_apply, affD_apply, Finset.sum_Ico_eq_sub _ h]

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

theorem affMap_affD (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) (m r : ℕ)
    (c : AffChain F m) : affMap L (m + 1) (affD F m r c) = affD G m r (affMap L m c) := by
  rw [affD_apply, affD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affMap_affHt L hL, affMap_affSdIter L hL]

end ChainHomotopy
/-! ### Carriers of the standard chains -/

/-- Two linear maps agree on chains supported on `s` once they agree on its vertex lists. -/
theorem affChain_eq_of_supported {F : Type*} {m : ℕ} {N : Type*} [AddCommGroup N] [Module ℝ N]
    {φ ψ : AffChain F m →ₗ[ℝ] N} {s : Set (Fin (m + 1) → F)}
    (h : ∀ w ∈ s, φ (Finsupp.single w 1) = ψ (Finsupp.single w 1)) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ s) : φ c = ψ c := by
  have h' := map_mem_of_mem_supported (φ - ψ) (T := ⊥) (fun w hw => by
    rw [LinearMap.sub_apply, h w hw, sub_self]
    exact Submodule.zero_mem _) hc
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h'
  exact h'

theorem affBoundary_mem_carrier {F : Type*} {m : ℕ} {A : Set F} {c : AffChain F (m + 1)}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) A)) :
    affBoundary F m c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) := by
  refine map_mem_of_mem_supported (affBoundary F m) (fun w hw => ?_) hc
  rw [affBoundary_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported ℝ _ fun j => hw _

theorem affMap_mem_carrier {F G : Type*} (L : F → G) {m : ℕ} {A : Set F} {B : Set G}
    (hL : Set.MapsTo L A B) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affMap L m c ∈ Finsupp.supported ℝ ℝ (carrierSet m B) := by
  refine map_mem_of_mem_supported (affMap L m) (fun w hw => ?_) hc
  rw [affMap_single]
  exact Finsupp.single_mem_supported ℝ _ fun j => hL (hw j)

section CarrierChains

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affSd_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affSd F m c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) := by
  refine map_mem_of_mem_supported (affSd F m) (fun w hw => ?_) hc
  have hsub : carrierSet m (convexHull ℝ (Set.range w)) ⊆ carrierSet m A :=
    fun u hu j => convexHull_min (Set.range_subset_iff.2 hw) hA (hu j)
  exact Finsupp.supported_mono hsub (affSd_single_mem_carrier m w)

theorem affSdIter_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) (r : ℕ) :
    ∀ {c : AffChain F m}, c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) →
      affSdIter F m r c ∈ Finsupp.supported ℝ ℝ (carrierSet m A) := by
  induction r with
  | zero => exact fun hc => hc
  | succ r ih => exact fun hc => ih (affSd_mem_carrier hA hc)

theorem affHt_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affHt F m c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) A) := by
  refine map_mem_of_mem_supported (affHt F m) (fun w hw => ?_) hc
  have hsub : carrierSet (m + 1) (convexHull ℝ (Set.range w)) ⊆ carrierSet (m + 1) A :=
    fun u hu j => convexHull_min (Set.range_subset_iff.2 hw) hA (hu j)
  exact Finsupp.supported_mono hsub (affHt_single_mem_carrier m w)

theorem affD_mem_carrier {m : ℕ} {A : Set F} (hA : Convex ℝ A) (r : ℕ) {c : AffChain F m}
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m A)) :
    affD F m r c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) A) := by
  rw [affD_apply]
  exact Submodule.sum_mem _ fun i _ => affHt_mem_carrier hA (affSdIter_mem_carrier hA i hc)

end CarrierChains

theorem stdVert_single_mem_carrier (k : ℕ) :
    Finsupp.single (stdVert k) (1 : ℝ) ∈
      Finsupp.supported ℝ ℝ (carrierSet k (stdSimplexAff k)) :=
  Finsupp.single_mem_supported ℝ _ (stdVert_mem_stdSimplexAff k)

theorem affSd_stdVert_mem (k : ℕ) :
    affSd _ k (Finsupp.single (stdVert k) (1 : ℝ)) ∈
      Finsupp.supported ℝ ℝ (carrierSet k (stdSimplexAff k)) :=
  affSd_mem_carrier (stdSimplexAff_convex k) (stdVert_single_mem_carrier k)

theorem affHt_stdVert_mem (k : ℕ) :
    affHt _ k (Finsupp.single (stdVert k) (1 : ℝ)) ∈
      Finsupp.supported ℝ ℝ (carrierSet (k + 1) (stdSimplexAff k)) :=
  affHt_mem_carrier (stdSimplexAff_convex k) (stdVert_single_mem_carrier k)

theorem affD_stdVert_mem (k r : ℕ) :
    affD _ k r (Finsupp.single (stdVert k) (1 : ℝ)) ∈
      Finsupp.supported ℝ ℝ (carrierSet (k + 1) (stdSimplexAff k)) :=
  affD_mem_carrier (stdSimplexAff_convex k) r (stdVert_single_mem_carrier k)

theorem affVert_comp_stdVert {k m : ℕ} (w : Fin (m + 1) → Fin k → ℝ) :
    affVert w ∘ stdVert m = w := by
  funext i
  exact affVert_stdVert_apply w i

/-- The boundary of the standard vertex list, pushed into the faces. -/
theorem affMap_faceMap_stdVert {k : ℕ} (i : Fin (k + 2)) :
    affMap (faceMap i) k (Finsupp.single (stdVert k) 1) =
      Finsupp.single (stdVert (k + 1) ∘ i.succAbove) 1 := by
  rw [affMap_single, faceMap_comp_stdVert]

/-! ### Realising affine chains on smooth simplices -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Classical in
/-- The smooth simplex `σ ∘ affVert w` for a vertex list `w` in the model simplex `Δ^k`. (For a
vertex list leaving `Δ^k` a fixed constant simplex is used; all statements below assume the
vertex lists lie in `Δ^k`.) -/
def SmoothSimplex.affComp {k m : ℕ} (σ : SmoothSimplex I M k) (w : Fin (m + 1) → Fin k → ℝ) :
    SmoothSimplex I M m :=
  if hw : ∀ j, w j ∈ stdSimplexAff k then
    σ.comp (affVert w) (contDiff_affVert w) (mapsTo_affVert hw)
  else σ.comp (fun _ => 0) contDiff_const (fun _ _ => zero_mem_stdSimplexAff k)

theorem SmoothSimplex.affComp_apply {k m : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) (x : stdSimplexAff m) :
    (σ.affComp w).1 x = σ.1 ⟨affVert w x, mapsTo_affVert hw x.2⟩ := by
  rw [SmoothSimplex.affComp, dite_eq_left hw]
  rfl

theorem SmoothSimplex.affComp_face {k m : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 2) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) (i : Fin (m + 2)) :
    (σ.affComp w).face i = σ.affComp (w ∘ i.succAbove) := by
  have hw' : ∀ j, (w ∘ i.succAbove) j ∈ stdSimplexAff k := fun j => hw _
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.face_apply, SmoothSimplex.affComp_apply σ w hw,
    SmoothSimplex.affComp_apply σ (w ∘ i.succAbove) hw']
  exact congrArg σ.1 (Subtype.ext (affVert_faceMap w i x))

theorem SmoothSimplex.face_affComp {k m : ℕ} (σ : SmoothSimplex I M (k + 1))
    (i : Fin (k + 2)) (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) :
    (σ.face i).affComp w = σ.affComp (faceMap i ∘ w) := by
  have hw' : ∀ j, (faceMap i ∘ w) j ∈ stdSimplexAff (k + 1) :=
    fun j => faceMap_mem_stdSimplexAff i (hw j)
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.affComp_apply _ w hw, SmoothSimplex.face_apply,
    SmoothSimplex.affComp_apply σ _ hw']
  refine congrArg σ.1 (Subtype.ext ?_)
  change faceMap i (affVert w x) = affVert (faceMap i ∘ w) x
  rw [faceMap_eq_affVert, affVert_affVert]

theorem SmoothSimplex.affComp_stdVert {k : ℕ} (σ : SmoothSimplex I M k) :
    σ.affComp (stdVert k) = σ := by
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.affComp_apply σ _ (stdVert_mem_stdSimplexAff k)]
  have h : (⟨affVert (stdVert k) x, mapsTo_affVert (stdVert_mem_stdSimplexAff k) x.2⟩ :
      stdSimplexAff k) = x := Subtype.ext (affVert_stdVert (x : Fin k → ℝ))
  rw [h]

theorem SmoothSimplex.affComp_affComp {k m n : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k)
    (u : Fin (n + 1) → Fin m → ℝ) (hu : ∀ j, u j ∈ stdSimplexAff m) :
    (σ.affComp w).affComp u = σ.affComp (affVert w ∘ u) := by
  have hwu : ∀ j, (affVert w ∘ u) j ∈ stdSimplexAff k := fun j => mapsTo_affVert hw (hu j)
  apply SmoothSimplex.ext
  intro x
  rw [SmoothSimplex.affComp_apply _ u hu, SmoothSimplex.affComp_apply σ w hw,
    SmoothSimplex.affComp_apply σ _ hwu]
  exact congrArg σ.1 (Subtype.ext (affVert_affVert w u x))

/-- Evaluate a smooth cochain on the affine chain `c` in the model simplex of `σ`, pushed
forward by `σ`. -/
def chainEval {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m) :
    AffChain (Fin k → ℝ) m →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun w => f (σ.affComp w)

theorem chainEval_single {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m)
    (w : Fin (m + 1) → Fin k → ℝ) (r : ℝ) :
    chainEval σ f (Finsupp.single w r) = r * f (σ.affComp w) := by
  rw [chainEval, Finsupp.linearCombination_single, smul_eq_mul]

theorem chainEval_add {k m : ℕ} (σ : SmoothSimplex I M k) (f g : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) m) :
    chainEval σ (f + g) c = chainEval σ f c + chainEval σ g c := by
  have h : chainEval σ (f + g) = chainEval σ f + chainEval σ g :=
    affChain_ext fun w => by
      rw [LinearMap.add_apply, chainEval_single, chainEval_single, chainEval_single,
        Pi.add_apply, mul_add]
  exact LinearMap.congr_fun h c

theorem chainEval_smul {k m : ℕ} (σ : SmoothSimplex I M k) (r : ℝ) (f : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) m) :
    chainEval σ (r • f) c = r * chainEval σ f c := by
  have h : chainEval σ (r • f) = r • chainEval σ f :=
    affChain_ext fun w => by
      rw [LinearMap.smul_apply, chainEval_single, chainEval_single, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      ring
  exact LinearMap.congr_fun h c

theorem chainEval_coboundary {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) (m + 1))
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet (m + 1) (stdSimplexAff k))) :
    chainEval σ (smoothCoboundary m f) c = chainEval σ f (affBoundary _ m c) := by
  have h := affChain_eq_of_supported (φ := chainEval σ (smoothCoboundary m f))
    (ψ := chainEval σ f ∘ₗ affBoundary _ m) (fun w hw => by
      rw [LinearMap.comp_apply, chainEval_single, affBoundary_single, map_sum, one_mul,
        smoothCoboundary_apply]
      simp only [map_smul, chainEval_single, SmoothSimplex.affComp_face σ w hw, one_mul,
        smul_eq_mul]) hc
  exact h

theorem chainEval_face {k m : ℕ} (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2))
    (f : SmoothCochain I M m) (c : AffChain (Fin k → ℝ) m)
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m (stdSimplexAff k))) :
    chainEval (σ.face i) f c = chainEval σ f (affMap (faceMap i) m c) := by
  have h := affChain_eq_of_supported (φ := chainEval (σ.face i) f)
    (ψ := chainEval σ f ∘ₗ affMap (faceMap i) m) (fun w hw => by
      rw [LinearMap.comp_apply, chainEval_single, affMap_single, chainEval_single,
        SmoothSimplex.face_affComp σ i w hw]) hc
  exact h

theorem chainEval_affComp {k m n : ℕ} (σ : SmoothSimplex I M k) (w : Fin (m + 1) → Fin k → ℝ)
    (hw : ∀ j, w j ∈ stdSimplexAff k) (f : SmoothCochain I M n) (c : AffChain (Fin m → ℝ) n)
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet n (stdSimplexAff m))) :
    chainEval (σ.affComp w) f c = chainEval σ f (affMap (affVert w) n c) := by
  have h := affChain_eq_of_supported (φ := chainEval (σ.affComp w) f)
    (ψ := chainEval σ f ∘ₗ affMap (affVert w) n) (fun u hu => by
      rw [LinearMap.comp_apply, chainEval_single, affMap_single, chainEval_single,
        SmoothSimplex.affComp_affComp σ w hw u hu]) hc
  exact h

theorem chainEval_stdVert {k : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M k) :
    chainEval σ f (Finsupp.single (stdVert k) 1) = f σ := by
  rw [chainEval_single, one_mul, SmoothSimplex.affComp_stdVert]

/-! ### Subdivision of smooth cochains and its homotopy -/

/-- The subdivision operator on smooth cochains, dual to barycentric subdivision of smooth
simplices: `(Sd f) σ = f (Sd σ)`. -/
def smoothSd (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothCochain I M k where
  toFun f σ := chainEval σ f (affSd _ k (Finsupp.single (stdVert k) 1))
  map_add' f g := by
    funext σ
    exact chainEval_add σ f g _
  map_smul' r f := by
    funext σ
    exact chainEval_smul σ r f _

theorem smoothSd_apply (k : ℕ) (f : SmoothCochain I M k) (σ : SmoothSimplex I M k) :
    smoothSd k f σ = chainEval σ f (affSd _ k (Finsupp.single (stdVert k) 1)) :=
  rfl

/-- In degree zero subdivision is the identity. -/
theorem smoothSd_zero (f : SmoothCochain I M 0) : smoothSd 0 f = f := by
  funext σ
  rw [smoothSd_apply, affSd_zero, chainEval_stdVert]

/-- Subdivision commutes with the coboundary. -/
theorem smoothCoboundary_smoothSd (k : ℕ) (f : SmoothCochain I M k) :
    smoothCoboundary k (smoothSd k f) = smoothSd (k + 1) (smoothCoboundary k f) := by
  funext τ
  rw [smoothCoboundary_apply, smoothSd_apply, chainEval_coboundary τ f _ (affSd_stdVert_mem _),
    affBoundary_affSd, affBoundary_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothSd_apply, chainEval_face τ i f _ (affSd_stdVert_mem k),
    affMap_affSd _ (fun n v => faceMap_affBary i v), affMap_faceMap_stdVert, map_smul, map_smul,
    smul_eq_mul]

/-- The subdivision homotopy on smooth cochains, `(H f) σ = f (T σ)`. -/
def smoothHt (k : ℕ) : SmoothCochain I M (k + 1) →ₗ[ℝ] SmoothCochain I M k where
  toFun f σ := chainEval σ f (affHt _ k (Finsupp.single (stdVert k) 1))
  map_add' f g := by
    funext σ
    exact chainEval_add σ f g _
  map_smul' r f := by
    funext σ
    exact chainEval_smul σ r f _

theorem smoothHt_apply (k : ℕ) (f : SmoothCochain I M (k + 1)) (σ : SmoothSimplex I M k) :
    smoothHt k f σ = chainEval σ f (affHt _ k (Finsupp.single (stdVert k) 1)) :=
  rfl

/-- In degree zero: `H (δ f) = f - Sd f` (both sides vanish). -/
theorem smoothHt_smoothCoboundary_zero (f : SmoothCochain I M 0) :
    smoothHt 0 (smoothCoboundary 0 f) = f - smoothSd 0 f := by
  rw [smoothSd_zero, sub_self]
  funext σ
  rw [smoothHt_apply, affHt_zero, map_zero]
  rfl

/-- The cochain homotopy identity `δ H + H δ = 1 - Sd` in positive degree. -/
theorem smoothCoboundary_smoothHt_add (k : ℕ) (f : SmoothCochain I M (k + 1)) :
    smoothCoboundary k (smoothHt k f) + smoothHt (k + 1) (smoothCoboundary (k + 1) f) =
      f - smoothSd (k + 1) f := by
  funext σ
  rw [Pi.add_apply, Pi.sub_apply, smoothHt_apply,
    chainEval_coboundary σ f _ (affHt_stdVert_mem (k + 1)), affBoundary_affHt,
    map_sub, map_sub, chainEval_stdVert, ← smoothSd_apply,
    smoothCoboundary_apply, affBoundary_single, map_sum, map_sum]
  have h : ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * smoothHt k f (σ.face i) =
      ∑ i : Fin (k + 2), chainEval σ f (affHt _ k
        ((-1 : ℝ) ^ (i : ℕ) • Finsupp.single (stdVert (k + 1) ∘ i.succAbove) 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothHt_apply, chainEval_face σ i f _ (affHt_stdVert_mem k),
      affMap_affHt _ (fun n v => faceMap_affBary i v), affMap_faceMap_stdVert, map_smul,
      map_smul, smul_eq_mul]
  rw [h]
  ring

/-- Cochain subdivision is dual to chain subdivision. -/
theorem chainEval_smoothSd {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m)
    (c : AffChain (Fin k → ℝ) m)
    (hc : c ∈ Finsupp.supported ℝ ℝ (carrierSet m (stdSimplexAff k))) :
    chainEval σ (smoothSd m f) c = chainEval σ f (affSd _ m c) := by
  have h := affChain_eq_of_supported (φ := chainEval σ (smoothSd m f))
    (ψ := chainEval σ f ∘ₗ affSd _ m) (fun w hw => by
      rw [LinearMap.comp_apply, chainEval_single, one_mul, smoothSd_apply,
        chainEval_affComp σ w hw f _ (affSd_stdVert_mem m),
        affMap_affSd _ (fun n v => affVert_affBary w v), affMap_single, affVert_comp_stdVert])
    hc
  exact h

/-- Iterated subdivision of smooth cochains. -/
def smoothSdIter (k : ℕ) : ℕ → SmoothCochain I M k →ₗ[ℝ] SmoothCochain I M k
  | 0 => LinearMap.id
  | r + 1 => smoothSd k ∘ₗ smoothSdIter k r

theorem chainEval_smoothSdIter {k m : ℕ} (σ : SmoothSimplex I M k) (f : SmoothCochain I M m)
    (r : ℕ) : ∀ (c : AffChain (Fin k → ℝ) m),
      c ∈ Finsupp.supported ℝ ℝ (carrierSet m (stdSimplexAff k)) →
      chainEval σ (smoothSdIter m r f) c = chainEval σ f (affSdIter _ m r c) := by
  induction r with
  | zero => exact fun c _ => rfl
  | succ r ih =>
    intro c hc
    simp only [smoothSdIter, affSdIter, LinearMap.comp_apply]
    rw [chainEval_smoothSd σ _ c hc, ih _ (affSd_mem_carrier (stdSimplexAff_convex k) hc)]

theorem smoothSdIter_apply (k r : ℕ) (f : SmoothCochain I M k) (σ : SmoothSimplex I M k) :
    smoothSdIter k r f σ = chainEval σ f (affSdIter _ k r (Finsupp.single (stdVert k) 1)) := by
  rw [← chainEval_smoothSdIter σ f r _ (stdVert_single_mem_carrier k), chainEval_stdVert]

theorem smoothCoboundary_smoothSdIter (k r : ℕ) (f : SmoothCochain I M k) :
    smoothCoboundary k (smoothSdIter k r f) = smoothSdIter (k + 1) r (smoothCoboundary k f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [smoothSdIter, LinearMap.comp_apply]
    rw [smoothCoboundary_smoothSd, ih]

/-! ### Subdivision induces the identity on cohomology -/

/-- Subdivision as a map of cocycles. -/
def smoothSdCocycle (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ] (smoothCoboundary (I := I) (M := M) k).ker :=
  (smoothSd k ∘ₗ (smoothCoboundary (I := I) (M := M) k).ker.subtype).codRestrict _ fun α => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      smoothCoboundary_smoothSd]
    have hα : smoothCoboundary k (α : SmoothCochain I M k) = 0 := α.property
    rw [hα, map_zero]

theorem smoothSdCocycle_apply (k : ℕ) (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothSdCocycle k α : SmoothCochain I M k) = smoothSd k α :=
  rfl

/-- Subdivision does not change the smooth singular cohomology class of a cocycle. -/
theorem smoothCocycleClass_smoothSdCocycle (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    smoothCocycleClass k (smoothSdCocycle k α) = smoothCocycleClass k α := by
  cases k with
  | zero =>
    congr 1
    apply Subtype.ext
    rw [smoothSdCocycle_apply, smoothSd_zero]
  | succ j =>
    refine (smoothCocycleClass_eq_iff j _ _).2 ⟨-smoothHt j α, ?_⟩
    have hα : smoothCoboundary (j + 1) (α : SmoothCochain I M (j + 1)) = 0 := α.property
    have h := smoothCoboundary_smoothHt_add j (α : SmoothCochain I M (j + 1))
    rw [hα, map_zero, add_zero] at h
    rw [map_neg, h, smoothSdCocycle_apply, neg_sub]

end Smooth

/-! ### Small simplices -/

theorem mem_stdSimplexAff_of_baryCoord {k : ℕ} {x : Fin k → ℝ}
    (hx : baryCoord x ∈ stdBary (k + 1)) : x ∈ stdSimplexAff k := by
  refine ⟨fun i : Fin k => ?_, ?_⟩
  · have h := hx.1 i.succ
    rwa [baryCoord, Fin.cons_succ] at h
  · have h := hx.1 0
    rw [baryCoord, Fin.cons_zero, sub_nonneg] at h
    exact h

theorem tail_mem_stdSimplexAff {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ∈ stdBary (k + 1)) :
    baryTail p ∈ stdSimplexAff k := by
  refine ⟨fun i : Fin k => hp.1 i.succ, ?_⟩
  have h := hp.2
  rw [Fin.sum_univ_succ] at h
  have h0 := hp.1 0
  change ∑ i : Fin k, p i.succ ≤ 1
  linarith

theorem convexHull_subset_stdSimplexAff {k n : ℕ} {w : Fin (n + 1) → Fin k → ℝ}
    (hw : ∀ j, baryCoord (w j) ∈ stdBary (k + 1)) :
    convexHull ℝ (Set.range w) ⊆ stdSimplexAff k :=
  convexHull_min (Set.range_subset_iff.2 fun j => mem_stdSimplexAff_of_baryCoord (hw j))
    (stdSimplexAff_convex k)

section Small

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

/-- A smooth simplex is `U`-small when its image lies in one member of the family `U` (then it is
a smooth simplex of that open submanifold, `SmoothSimplex.restrict`). -/
def SmoothSimplex.IsSmall {k : ℕ} (σ : SmoothSimplex I M k) : Prop :=
  ∃ i, ∀ x, σ.1 x ∈ U i

/-- `σ` is `r`-fine for `U`: for every affine simplex in the model simplex of barycentric
diameter at most `(k/(k+1))^r`, the extension of `σ` maps its convex hull into one member of
`U`. -/
def SmoothSimplex.FineSmall {k : ℕ} (σ : SmoothSimplex I M k) (r : ℕ) : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 1) → Fin k → ℝ), (∀ j, baryCoord (w j) ∈ stdBary (k + 1)) →
    Metric.diam (Set.range (baryCoord ∘ w)) ≤ ((k : ℝ) / (k + 1)) ^ r →
      ∃ l, ∀ x ∈ convexHull ℝ (Set.range w), σ.extension x ∈ U l

variable {U}

theorem SmoothSimplex.affComp_isSmall_of_hull {k m : ℕ} (σ : SmoothSimplex I M k)
    (w : Fin (m + 1) → Fin k → ℝ) (hw : ∀ j, w j ∈ stdSimplexAff k) {l : ι}
    (h : ∀ x ∈ convexHull ℝ (Set.range w), σ.extension x ∈ U l) :
    (σ.affComp w).IsSmall U :=
  ⟨l, fun x => by
    rw [σ.affComp_apply w hw, ← σ.extension_apply]
    exact h _ (affVert_mem_convexHull w x.2)⟩

/-- Lebesgue number argument: every smooth simplex is `r`-fine for some `r`. -/
theorem SmoothSimplex.exists_fineSmall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} (σ : SmoothSimplex I M k) : ∃ r, σ.FineSmall U r := by
  have htail : Continuous (baryTail : (Fin (k + 1) → ℝ) → Fin k → ℝ) := continuous_baryTail
  have hcont : ContinuousOn (σ.extension ∘ baryTail) (baryTail ⁻¹' σ.extensionDomain) := by
    refine ContinuousOn.comp (t := σ.extensionDomain) σ.contMDiffOn_extension.continuousOn
      htail.continuousOn ?_
    intro p hp
    exact hp
  have hopen : ∀ l, IsOpen (baryTail ⁻¹' σ.extensionDomain ∩ (σ.extension ∘ baryTail) ⁻¹' U l) :=
    fun l => hcont.isOpen_inter_preimage (σ.isOpen_extensionDomain.preimage htail) (hU l)
  have hcover : stdBary (k + 1) ⊆
      ⋃ l, (baryTail ⁻¹' σ.extensionDomain ∩ (σ.extension ∘ baryTail) ⁻¹' U l) := by
    intro p hp
    obtain ⟨l, hl⟩ := hcov (σ.extension (baryTail p))
    exact Set.mem_iUnion.2
      ⟨l, σ.stdSimplexAff_subset_extensionDomain (tail_mem_stdSimplexAff hp), hl⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_stdBary (k + 1)) hopen hcover
  have hf1 : (k : ℝ) / (k + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hf1
  refine ⟨r, fun n w hw hd => ?_⟩
  obtain ⟨l, hl⟩ := hball (baryCoord (w 0)) (hw 0)
  refine ⟨l, fun x hx => ?_⟩
  have hmem : baryCoord x ∈ convexHull ℝ (Set.range (baryCoord ∘ w)) := by
    rw [Set.range_comp]
    exact image_convexHull_subset baryCoord baryCoord_two _ ⟨x, hx, rfl⟩
  have hdist : dist (baryCoord x) (baryCoord (w 0)) < δ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hd hr)
    rw [← convexHull_diam]
    exact Metric.dist_le_diam_of_mem
      (isBounded_convexHull.2 (Set.finite_range _).isBounded) hmem
      (subset_convexHull ℝ _ ⟨0, rfl⟩)
  have h := (hl hdist).2
  rw [Set.mem_preimage, Function.comp_apply, tail_baryCoord] at h
  exact h

theorem SmoothSimplex.FineSmall.mono {k : ℕ} {σ : SmoothSimplex I M k} {r r' : ℕ}
    (h : σ.FineSmall U r) (hr : r ≤ r') : σ.FineSmall U r' :=
  fun n w hw hd => h n w hw (hd.trans (pow_le_pow_of_le_one (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith)).le hr))

/-- Fineness passes to faces (face maps are isometries in barycentric coordinates). -/
theorem SmoothSimplex.FineSmall.face {k : ℕ} {σ : SmoothSimplex I M (k + 1)} {r : ℕ}
    (h : σ.FineSmall U r) (i : Fin (k + 2)) : (σ.face i).FineSmall U r := by
  intro n w hw hd
  have hcomp : baryCoord ∘ (faceMap i ∘ w) =
      (fun p : Fin (k + 1) → ℝ => (Fin.insertNth i 0 p : Fin (k + 2) → ℝ)) ∘ (baryCoord ∘ w) := by
    funext j
    exact baryCoord_faceMap i (w j)
  have hw' : ∀ j, baryCoord ((faceMap i ∘ w) j) ∈ stdBary (k + 2) := fun j => by
    rw [Function.comp_apply, baryCoord_faceMap]
    exact insertNth_zero_mem_stdBary i (hw j)
  have hd' : Metric.diam (Set.range (baryCoord ∘ (faceMap i ∘ w))) ≤
      (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ^ r := by
    rw [hcomp, Set.range_comp, (isometry_insertNth_zero i).diam_image]
    exact hd.trans (pow_le_pow_left₀ (by positivity) (div_succ_le_div_succ k) r)
  obtain ⟨l, hl⟩ := h n (faceMap i ∘ w) hw' hd'
  refine ⟨l, fun x hx => ?_⟩
  have hxΔ : x ∈ stdSimplexAff k := convexHull_subset_stdSimplexAff hw hx
  have hmem : faceMap i x ∈ convexHull ℝ (Set.range (faceMap i ∘ w)) := by
    rw [Set.range_comp]
    refine image_convexHull_subset (faceMap i) (fun x y a b hab => ?_) _ ⟨x, hx, rfl⟩
    rw [faceMap_eq_affVert]
    exact affVert_two _ x y a b hab
  have e2 : (σ.face i).extension x = σ.extension (faceMap i x) := by
    have e1 := (σ.face i).extension_apply ⟨x, hxΔ⟩
    have e3 := σ.extension_apply ⟨faceMap i x, faceMap_mem_stdSimplexAff i hxΔ⟩
    rw [SmoothSimplex.face_apply] at e1
    exact e1.trans e3.symm
  rw [e2]
  exact hl _ hmem

theorem SmoothSimplex.FineSmall.isSmall_of_mem_support {k : ℕ} {σ : SmoothSimplex I M k}
    {r : ℕ} (h : σ.FineSmall U r) {w : Fin (k + 1) → Fin k → ℝ}
    (hw : w ∈ (affSdIter (Fin k → ℝ) k r (Finsupp.single (stdVert k) 1)).support) :
    (σ.affComp w).IsSmall U := by
  obtain ⟨hv, hd⟩ := baryCoord_mem_meshSet_of_mem_support hw
  obtain ⟨l, hl⟩ := h k w hv hd
  exact σ.affComp_isSmall_of_hull w (fun j => mem_stdSimplexAff_of_baryCoord (hv j)) hl

/-- Stage (b): iterated subdivision makes every smooth simplex `U`-small. -/
theorem exists_affSdIter_isSmall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {k : ℕ}
    (σ : SmoothSimplex I M k) :
    ∃ r : ℕ, ∀ r' ≥ r, ∀ w ∈ (affSdIter (Fin k → ℝ) k r' (Finsupp.single (stdVert k) 1)).support,
      (σ.affComp w).IsSmall U := by
  obtain ⟨r, hr⟩ := σ.exists_fineSmall hU hcov
  exact ⟨r, fun r' hr' w hw => (hr.mono hr').isSmall_of_mem_support hw⟩

/-- A `U`-small simplex is `0`-fine. -/
theorem SmoothSimplex.IsSmall.fineSmall_zero {k : ℕ} {σ : SmoothSimplex I M k}
    (h : σ.IsSmall U) : σ.FineSmall U 0 := by
  obtain ⟨l, hl⟩ := h
  intro n w hw _
  refine ⟨l, fun x hx => ?_⟩
  have hxΔ := convexHull_subset_stdSimplexAff hw hx
  have e : σ.extension x = σ.1 ⟨x, hxΔ⟩ := σ.extension_apply ⟨x, hxΔ⟩
  rw [e]
  exact hl _

/-- Every `0`-simplex is small for a cover. -/
theorem SmoothSimplex.isSmall_zero (hcov : ∀ x, ∃ i, x ∈ U i) (σ : SmoothSimplex I M 0) :
    σ.IsSmall U := by
  obtain ⟨i, hi⟩ := hcov (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩)
  refine ⟨i, fun x => ?_⟩
  have hx : x = ⟨0, zero_mem_stdSimplexAff 0⟩ := Subtype.ext (Subsingleton.elim _ _)
  rw [hx]
  exact hi

/-! ### Cochains vanishing on small simplices -/

theorem chainEval_eq_zero_of_supported {k m : ℕ} (σ : SmoothSimplex I M k)
    {f : SmoothCochain I M m} (hf : ∀ τ : SmoothSimplex I M m, τ.IsSmall U → f τ = 0)
    {c : AffChain (Fin k → ℝ) m}
    (hc : c ∈ Finsupp.supported ℝ ℝ {w | (σ.affComp w).IsSmall U}) : chainEval σ f c = 0 := by
  have h := map_mem_of_mem_supported (chainEval σ f) (T := ⊥) (fun w hw => by
    rw [chainEval_single, hf _ hw, mul_zero]
    exact Submodule.zero_mem _) hc
  exact (Submodule.mem_bot ℝ).1 h

theorem chainEval_affSdIter_eq_zero {k r : ℕ} {σ : SmoothSimplex I M k} (h : σ.FineSmall U r)
    {f : SmoothCochain I M k} (hf : ∀ τ : SmoothSimplex I M k, τ.IsSmall U → f τ = 0) :
    chainEval σ f (affSdIter _ k r (Finsupp.single (stdVert k) 1)) = 0 :=
  chainEval_eq_zero_of_supported σ hf
    ((Finsupp.mem_supported ℝ _).2 fun _ hw => h.isSmall_of_mem_support (Finset.mem_coe.1 hw))

theorem chainEval_affHt_affSdIter_eq_zero {k i : ℕ} {τ : SmoothSimplex I M k}
    (h : τ.FineSmall U i) {f : SmoothCochain I M (k + 1)}
    (hf : ∀ ρ : SmoothSimplex I M (k + 1), ρ.IsSmall U → f ρ = 0) :
    chainEval τ f (affHt _ k (affSdIter _ k i (Finsupp.single (stdVert k) 1))) = 0 := by
  refine chainEval_eq_zero_of_supported τ hf ?_
  have hS : affSdIter (Fin k → ℝ) k i (Finsupp.single (stdVert k) 1) ∈ Finsupp.supported ℝ ℝ
      {u | (∀ j, u j ∈ stdSimplexAff k) ∧
        ∃ l, ∀ x ∈ convexHull ℝ (Set.range u), τ.extension x ∈ U l} :=
    (Finsupp.mem_supported ℝ _).2 fun u hu => by
      obtain ⟨hv, hd⟩ := baryCoord_mem_meshSet_of_mem_support (Finset.mem_coe.1 hu)
      exact ⟨fun j => mem_stdSimplexAff_of_baryCoord (hv j), h k u hv hd⟩
  refine map_mem_of_mem_supported (affHt _ k) (fun u hu => ?_) hS
  obtain ⟨huΔ, l, hl⟩ := hu
  have hsub : carrierSet (k + 1) (convexHull ℝ (Set.range u)) ⊆
      {w | (τ.affComp w).IsSmall U} := fun w hw =>
    τ.affComp_isSmall_of_hull w
      (fun j => convexHull_min (Set.range_subset_iff.2 huΔ) (stdSimplexAff_convex k) (hw j))
      (fun x hx => hl x (convexHull_min (Set.range_subset_iff.2 hw) (convex_convexHull ℝ _) hx))
  exact Finsupp.supported_mono hsub (affHt_single_mem_carrier k u)

/-! ### The homotopy contracting cochains that vanish on small simplices -/

open Classical in
/-- The subdivision depth of `σ`: the least `r` for which `σ` is `r`-fine. -/
noncomputable def SmoothSimplex.sdDepth (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} (σ : SmoothSimplex I M k) : ℕ :=
  Nat.find (σ.exists_fineSmall hU hcov)

theorem SmoothSimplex.fineSmall_sdDepth (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} (σ : SmoothSimplex I M k) : σ.FineSmall U (σ.sdDepth hU hcov) := by
  classical
  exact Nat.find_spec (σ.exists_fineSmall hU hcov)

theorem SmoothSimplex.sdDepth_le (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {k : ℕ} {σ : SmoothSimplex I M k} {r : ℕ} (h : σ.FineSmall U r) : σ.sdDepth hU hcov ≤ r := by
  classical
  exact Nat.find_min' (σ.exists_fineSmall hU hcov) h

/-- The homotopy `Ĥ`: `(Ĥ f) σ = f (D_{depth σ} σ)`. -/
def smallHt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ) :
    SmoothCochain I M (k + 1) →ₗ[ℝ] SmoothCochain I M k where
  toFun f σ := chainEval σ f (affD _ k (σ.sdDepth hU hcov) (Finsupp.single (stdVert k) 1))
  map_add' f g := by
    funext σ
    exact chainEval_add σ f g _
  map_smul' r f := by
    funext σ
    exact chainEval_smul σ r f _

theorem smallHt_apply (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ)
    (f : SmoothCochain I M (k + 1)) (σ : SmoothSimplex I M k) :
    smallHt hU hcov k f σ =
      chainEval σ f (affD _ k (σ.sdDepth hU hcov) (Finsupp.single (stdVert k) 1)) :=
  rfl

/-- `Ĥ f` vanishes on small simplices. -/
theorem smallHt_eq_zero_of_isSmall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (f : SmoothCochain I M (k + 1)) {σ : SmoothSimplex I M k} (hσ : σ.IsSmall U) :
    smallHt hU hcov k f σ = 0 := by
  rw [smallHt_apply, Nat.le_zero.1 (σ.sdDepth_le hU hcov hσ.fineSmall_zero), affD_zero_right,
    map_zero]

theorem chainEval_affD_face (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {k : ℕ}
    (σ : SmoothSimplex I M (k + 1)) (j : Fin (k + 2)) (f : SmoothCochain I M (k + 1))
    (hf : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → f τ = 0) :
    chainEval σ f (affD _ k (σ.sdDepth hU hcov)
      (Finsupp.single (stdVert (k + 1) ∘ j.succAbove) 1)) = smallHt hU hcov k f (σ.face j) := by
  have hle : (σ.face j).sdDepth hU hcov ≤ σ.sdDepth hU hcov :=
    (σ.face j).sdDepth_le hU hcov ((σ.fineSmall_sdDepth hU hcov).face j)
  rw [← affMap_faceMap_stdVert, ← affMap_affD _ (fun n v => faceMap_affBary j v),
    ← chainEval_face σ j f _ (affD_stdVert_mem k _),
    smallHt_apply, ← sub_eq_zero, ← map_sub, affD_sub k hle, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : (σ.face j).sdDepth hU hcov ≤ i := (Finset.mem_Ico.1 hi).1
  exact chainEval_affHt_affSdIter_eq_zero
    (((σ.face j).fineSmall_sdDepth hU hcov).mono hi') hf

/-- The homotopy identity for cochains vanishing on small simplices: `f = Ĥ δ f + δ Ĥ f`. -/
theorem eq_smallHt_of_vanish (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ)
    (f : SmoothCochain I M (k + 1))
    (hf : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → f τ = 0) :
    f = smallHt hU hcov (k + 1) (smoothCoboundary (k + 1) f) +
      smoothCoboundary k (smallHt hU hcov k f) := by
  funext σ
  have hV := affBoundary_affD k (σ.sdDepth hU hcov) (Finsupp.single (stdVert (k + 1)) 1)
  have hV' : Finsupp.single (stdVert (k + 1)) (1 : ℝ) =
      affBoundary _ (k + 1) (affD _ (k + 1) (σ.sdDepth hU hcov)
          (Finsupp.single (stdVert (k + 1)) 1)) +
        affD _ k (σ.sdDepth hU hcov) (affBoundary _ k (Finsupp.single (stdVert (k + 1)) 1)) +
        affSdIter _ (k + 1) (σ.sdDepth hU hcov) (Finsupp.single (stdVert (k + 1)) 1) := by
    rw [hV, sub_add_cancel]
  have h1 : f σ = chainEval σ f (affBoundary _ (k + 1) (affD _ (k + 1) (σ.sdDepth hU hcov)
          (Finsupp.single (stdVert (k + 1)) 1))) +
        chainEval σ f (affD _ k (σ.sdDepth hU hcov)
          (affBoundary _ k (Finsupp.single (stdVert (k + 1)) 1))) +
        chainEval σ f (affSdIter _ (k + 1) (σ.sdDepth hU hcov)
          (Finsupp.single (stdVert (k + 1)) 1)) := by
    rw [← map_add, ← map_add, ← hV', chainEval_stdVert]
  rw [h1, chainEval_affSdIter_eq_zero (σ.fineSmall_sdDepth hU hcov) hf, add_zero, Pi.add_apply,
    smallHt_apply, chainEval_coboundary σ f _ (affD_stdVert_mem (k + 1) _), smoothCoboundary_apply,
    affBoundary_single, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, chainEval_affD_face hU hcov σ j f hf]

/-- Stage (c), acyclicity: a cocycle vanishing on `U`-small simplices is the coboundary of a
cochain vanishing on `U`-small simplices. -/
theorem exists_vanish_coboundary_eq (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (f : SmoothCochain I M (k + 1))
    (hf : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → f τ = 0)
    (hδ : smoothCoboundary (k + 1) f = 0) :
    ∃ e : SmoothCochain I M k, (∀ τ : SmoothSimplex I M k, τ.IsSmall U → e τ = 0) ∧
      smoothCoboundary k e = f := by
  refine ⟨smallHt hU hcov k f, fun τ hτ => smallHt_eq_zero_of_isSmall hU hcov k f hτ, ?_⟩
  have h := eq_smallHt_of_vanish hU hcov k f hf
  rw [hδ, map_zero, zero_add] at h
  exact h.symm

/-- In degree zero a cochain vanishing on small simplices is zero. -/
theorem eq_zero_of_vanish_zero (hcov : ∀ x, ∃ i, x ∈ U i) (f : SmoothCochain I M 0)
    (hf : ∀ τ : SmoothSimplex I M 0, τ.IsSmall U → f τ = 0) : f = 0 := by
  funext σ
  exact hf σ (σ.isSmall_zero hcov)

/-- Stage (c), injectivity on cohomology: a cocycle whose restriction to small simplices is a
small coboundary is a coboundary. -/
theorem exists_coboundary_of_small (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (f : SmoothCochain I M (k + 1)) (hδ : smoothCoboundary (k + 1) f = 0)
    (h : SmoothCochain I M k)
    (hh : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → smoothCoboundary k h τ = f τ) :
    ∃ e : SmoothCochain I M k, smoothCoboundary k e = f := by
  obtain ⟨e, -, he⟩ := exists_vanish_coboundary_eq hU hcov k (f - smoothCoboundary k h)
    (fun τ hτ => by rw [Pi.sub_apply, hh τ hτ, sub_self])
    (by rw [map_sub, hδ, smoothCoboundary_smoothCoboundary, sub_zero])
  exact ⟨h + e, by rw [map_add, he, add_sub_cancel]⟩

/-- Stage (c), surjectivity on cohomology: a cochain that is a cocycle on small simplices agrees
on small simplices with a global cocycle. -/
theorem exists_cocycle_of_small (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (g : SmoothCochain I M k)
    (hg : ∀ τ : SmoothSimplex I M (k + 1), τ.IsSmall U → smoothCoboundary k g τ = 0) :
    ∃ f : SmoothCochain I M k, smoothCoboundary k f = 0 ∧
      ∀ τ : SmoothSimplex I M k, τ.IsSmall U → f τ = g τ := by
  obtain ⟨e, he0, he⟩ := exists_vanish_coboundary_eq hU hcov k (smoothCoboundary k g) hg
    (smoothCoboundary_smoothCoboundary k g)
  refine ⟨g - e, by rw [map_sub, he, sub_self], fun τ hτ => ?_⟩
  rw [Pi.sub_apply, he0 τ hτ, sub_zero]

end Small
