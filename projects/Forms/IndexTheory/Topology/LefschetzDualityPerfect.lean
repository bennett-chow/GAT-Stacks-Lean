import IndexTheory.Topology.LefschetzDualityFour
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Graded commutativity and perfect Lefschetz duality

Reversing the vertex order of singular simplices gives a cochain map that reverses cup products
up to the sign `(-1)^{pq}` and is naturally chain homotopic to the identity, so real cup products on
singular cohomology are graded commutative, also for relative–absolute products. With the
surjectivity of boundary and second-form cap maps in all degrees, the real Lefschetz pairing
against the canonical relative fundamental class has both radicals zero in every degree, for
compact oriented manifolds with boundary of dimension at least two.
-/
universe u

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

section Reversal

/-- A **reversal** of a simplicial set: an involution of the simplices in each degree which
intertwines every structure map `X.map f.op` with the structure map of the reversed morphism
`SimplexCategory.rev.map f`. For a singular simplicial set it is given by precomposing with the
vertex-reversing affine map of the standard simplex. -/
structure SSetReversal (X : SSet.{u}) where
  /-- The reversal of `n`-simplices. -/
  τ : ∀ n : ℕ, X _⦋n⦌ → X _⦋n⦌
  map_eq : ∀ {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (σ : X _⦋m⦌),
    τ n (X.map f.op σ) = X.map (SimplexCategory.rev.map f).op (τ m σ)
  τ_τ : ∀ (n : ℕ) (σ : X _⦋n⦌), τ n (τ n σ) = σ

/-- The orientation sign of the reversal of an `n`-simplex, `(-1)^(n(n+1)/2)`. -/
def revSign (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k + 1 => (-1) ^ (k + 1) * revSign k

theorem revSign_succ (k : ℕ) : revSign (k + 1) = (-1) ^ (k + 1) * revSign k := rfl

theorem revSign_mul_self (k : ℕ) : revSign k * revSign k = 1 := by
  induction k with
  | zero => simp [revSign]
  | succ k ih =>
    rw [revSign_succ]
    calc (-1 : ℝ) ^ (k + 1) * revSign k * ((-1) ^ (k + 1) * revSign k)
        = ((-1 : ℝ) ^ (k + 1) * (-1) ^ (k + 1)) * (revSign k * revSign k) := by ring
      _ = 1 := by rw [ih, ← pow_add, ← two_mul, pow_mul]; norm_num

theorem revSign_add (p q : ℕ) :
    revSign (p + q) = (-1) ^ (p * q) * (revSign p * revSign q) := by
  induction q with
  | zero => simp [revSign]
  | succ q ih =>
    rw [← add_assoc, revSign_succ, ih, revSign_succ, pow_add, mul_add, pow_add, mul_one]
    ring

theorem rev_map_subinterval {N : ℕ} (s a : ℕ) (h : s + a ≤ N) :
    SimplexCategory.rev.map (SimplexCategory.subinterval s a h) =
      SimplexCategory.subinterval (N - s - a) a (by omega) := by
  ext i : 3
  have hi : (i : ℕ) < a + 1 := i.isLt
  have hri : ((Fin.rev i : Fin _) : ℕ) < a + 1 := (Fin.rev i).isLt
  apply Fin.ext
  change ((⟨(Fin.rev i).val + s, by omega⟩ : Fin (N + 1)).rev).val = i.val + (N - s - a)
  have ha' : (SimplexCategory.rev.obj ⦋a⦌).len = a := rfl
  have hN' : (SimplexCategory.rev.obj ⦋N⦌).len = N := rfl
  simp only [Fin.val_rev]
  omega

variable {X : SSet.{u}} (R : SSetReversal X)

theorem SSetReversal.τ_δ {n : ℕ} (i : Fin (n + 2)) (σ : X _⦋n + 1⦌) :
    R.τ n (X.δ i σ) = X.δ i.rev (R.τ (n + 1) σ) := by
  have h := R.map_eq (SimplexCategory.δ i) σ
  rw [SimplexCategory.rev_map_δ] at h
  exact h

theorem ssetSub_congr {N : ℕ} (σ : X _⦋N⦌) {s s' a : ℕ} (hs : s = s') (h : s + a ≤ N)
    (h' : s' + a ≤ N) : ssetSub σ s a h = ssetSub σ s' a h' := by
  subst hs
  rfl

theorem SSetReversal.τ_ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a ≤ N) :
    R.τ a (ssetSub σ s a h) = ssetSub (R.τ N σ) (N - s - a) a (by omega) := by
  have hm := R.map_eq (SimplexCategory.subinterval s a h) σ
  rw [rev_map_subinterval] at hm
  exact hm

/-- The signed reversal of cochains, `(R f)(σ) = ε_k f(τ σ)` with `ε_k = (-1)^(k(k+1)/2)`. -/
def revCochain (k : ℕ) : SSetCochain X k →ₗ[ℝ] SSetCochain X k where
  toFun f σ := revSign k * f (R.τ k σ)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem revCochain_apply (k : ℕ) (f : SSetCochain X k) (σ : X _⦋k⦌) :
    revCochain R k f σ = revSign k * f (R.τ k σ) := rfl

theorem revCochain_revCochain (k : ℕ) (f : SSetCochain X k) :
    revCochain R k (revCochain R k f) = f := by
  funext σ
  rw [revCochain_apply, revCochain_apply, R.τ_τ, ← mul_assoc, revSign_mul_self, one_mul]

private theorem neg_one_pow_rev {k : ℕ} (j : Fin (k + 2)) :
    (-1 : ℝ) ^ (j.rev : ℕ) = (-1) ^ (k + 1) * (-1) ^ (j : ℕ) := by
  have hj : (j.rev : ℕ) + (j : ℕ) = k + 1 := by
    rw [Fin.val_rev]
    omega
  have h2 : (-1 : ℝ) ^ (j : ℕ) * (-1) ^ (j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ (j.rev : ℕ) = (-1) ^ (j.rev : ℕ) * ((-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) := by
        rw [h2, mul_one]
    _ = (-1) ^ ((j.rev : ℕ) + (j : ℕ)) * (-1) ^ (j : ℕ) := by rw [pow_add]; ring
    _ = _ := by rw [hj]

/-- The signed reversal is a cochain map. -/
theorem coboundary_revCochain (k : ℕ) (f : SSetCochain X k) :
    ssetCoboundary X k (revCochain R k f) = revCochain R (k + 1) (ssetCoboundary X k f) := by
  funext σ
  rw [ssetCoboundary_apply, revCochain_apply, ssetCoboundary_apply, revSign_succ]
  simp only [revCochain_apply, R.τ_δ]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.rev_rev, neg_one_pow_rev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Reversal turns the cup product around**: `R (f ⌣ g) = (-1)^(pq) R g ⌣ R f`. -/
theorem revCochain_cup (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) :
    revCochain R N (ssetCupTo N hN f g) =
      (-1 : ℝ) ^ (p * q) •
        ssetCupTo N (by omega : q + p = N) (revCochain R q g) (revCochain R p f) := by
  subst hN
  funext σ
  rw [revCochain_apply, ssetCupTo_apply, Pi.smul_apply, ssetCupTo_apply, revCochain_apply,
    revCochain_apply, smul_eq_mul]
  have h1 : ssetSub (R.τ (p + q) σ) 0 p (by omega) = R.τ p (ssetSub σ q p (by omega)) := by
    rw [R.τ_ssetSub]
    exact ssetSub_congr _ (by omega) _ _
  have h2 : ssetSub (R.τ (p + q) σ) p q (by omega) = R.τ q (ssetSub σ 0 q (by omega)) := by
    rw [R.τ_ssetSub]
    exact ssetSub_congr _ (by omega) _ _
  rw [h1, h2, revSign_add]
  ring

/-- Compatible reversals of two simplicial sets along a map. -/
def SSetReversal.Compatible {Y : SSet.{u}} (R' : SSetReversal Y) (φ : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (σ : X _⦋n⦌), φ.app _ (R.τ n σ) = R'.τ n (φ.app _ σ)

theorem revCochain_pullback {Y : SSet.{u}} (R' : SSetReversal Y) (φ : X ⟶ Y)
    (hφ : R.Compatible R' φ) (k : ℕ) (f : SSetCochain Y k) :
    revCochain R k (ssetCochainPullback φ k f) = ssetCochainPullback φ k (revCochain R' k f) := by
  funext σ
  rw [revCochain_apply, ssetCochainPullback_apply, ssetCochainPullback_apply, revCochain_apply,
    hφ]

end Reversal

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial
open DifferentialGeometry.Topology

namespace IndexTheory.DeRham

section SingularReversal

/-- The vertex-reversing map of the topological standard `n`-simplex. -/
def stdSimplexRev (n : ℕ) : C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 1))) :=
  ⟨StdSimplex.map Fin.rev, StdSimplex.continuous_map ℝ _⟩

theorem toSSetObjEquiv_map (X : TopCat.{0}) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (σ : (TopCat.toSSet.obj X) _⦋m⦌) :
    X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map f.op σ) =
      (X.toSSetObjEquiv _ σ).comp ⟨StdSimplex.map f, StdSimplex.continuous_map ℝ _⟩ :=
  rfl

/-- The reversal of the singular simplicial set of a space: precompose every singular simplex
with the vertex-reversing map of the standard simplex. -/
def singularReversal (X : TopCat.{0}) : SSetReversal (TopCat.toSSet.obj X) where
  τ n σ := (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp (stdSimplexRev n))
  map_eq {n m} f σ := by
    apply (X.toSSetObjEquiv _).injective
    rw [Equiv.apply_symm_apply, toSSetObjEquiv_map, toSSetObjEquiv_map, Equiv.apply_symm_apply]
    ext t
    change (X.toSSetObjEquiv _ σ) ((t.map Fin.rev).map f) =
      (X.toSSetObjEquiv _ σ) ((t.map (SimplexCategory.rev.map f)).map Fin.rev)
    congr 1
    rw [StdSimplex.map_map, StdSimplex.map_map]
    congr 1
    funext i
    show f i.rev = Fin.rev (Fin.rev (f i.rev))
    rw [Fin.rev_rev]
  τ_τ n σ := by
    apply (X.toSSetObjEquiv _).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext t
    change (X.toSSetObjEquiv _ σ) ((t.map Fin.rev).map Fin.rev) = (X.toSSetObjEquiv _ σ) t
    rw [StdSimplex.map_map]
    simp only [Fin.rev_rev]
    exact congrArg _ (StdSimplex.map_id t)

theorem singularReversal_compatible {X Y : TopCat.{0}} (g : X ⟶ Y) :
    (singularReversal X).Compatible (singularReversal Y) (TopCat.toSSet.map g) := by
  intro n σ
  rfl

/-- The integral orientation sign `(-1)^(n(n+1)/2)`. -/
def revSignZ (k : ℕ) : ℤ :=
  match k with
  | 0 => 1
  | k + 1 => (-1) ^ (k + 1) * revSignZ k

theorem revSign_eq_cast (k : ℕ) : revSign k = (revSignZ k : ℝ) := by
  induction k with
  | zero => simp [revSign, revSignZ]
  | succ k ih =>
    rw [revSign_succ, ih]
    simp [revSignZ]

theorem revSignZ_mul_self (k : ℕ) : revSignZ k * revSignZ k = 1 := by
  have h := revSign_mul_self k
  rw [revSign_eq_cast] at h
  exact_mod_cast h

variable {X : Type} [TopologicalSpace X]

private theorem smul_finset_sum {Mo : Type} [AddCommGroup Mo] {ι : Type}
    (s : Finset ι) (r : ℤ) (f : ι → Mo) : r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

theorem reprSymmSingle (n : ℕ) (σ : integralSingularSimplex n X)
    (z : ℤ) : (integralSingularChainRepr n X).symm (Finsupp.single σ z) =
      z • integralSimplexChain n σ := by
  rw [LinearEquiv.symm_apply_eq, map_zsmul, integralSingularChainRepr_simplex,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The signed reversal of integral singular chains, `σ ↦ ε_n (σ ∘ rev)`. -/
def revChain (n : ℕ) : (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  revSignZ n • ((integralSingularChainRepr n X).symm.toLinearMap.comp
    ((Finsupp.lmapDomain ℤ ℤ ((singularReversal (TopCat.of X)).τ n)).comp
      (integralSingularChainRepr n X).toLinearMap))

theorem revChain_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    revChain n (integralSimplexChain n σ) =
      revSignZ n • integralSimplexChain n ((singularReversal (TopCat.of X)).τ n σ) := by
  change revSignZ n • ((integralSingularChainRepr n X).symm (Finsupp.lmapDomain ℤ ℤ
    ((singularReversal (TopCat.of X)).τ n) (integralSingularChainRepr n X
      (integralSimplexChain n σ)))) = _
  rw [integralSingularChainRepr_simplex, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  apply (integralSingularChainRepr n X).injective
  rw [LinearEquiv.apply_symm_apply, integralSingularChainRepr_simplex]

theorem revChain_ext {n : ℕ} {Mo : Type} [AddCommGroup Mo] [Module ℤ Mo]
    {F G : (integralSingularChains X).X n →ₗ[ℤ] Mo}
    (h : ∀ σ, F (integralSimplexChain n σ) = G (integralSimplexChain n σ)) : F = G := by
  apply (integralSingularChainBasis n X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  exact h σ

theorem revChain_revChain (n : ℕ) (c : (integralSingularChains X).X n) :
    revChain n (revChain n c) = c := by
  have h : (revChain (X := X) n).comp (revChain n) = LinearMap.id := by
    apply revChain_ext
    intro σ
    rw [LinearMap.comp_apply, revChain_simplex, map_zsmul, revChain_simplex, smul_smul,
      revSignZ_mul_self, one_smul, (singularReversal (TopCat.of X)).τ_τ, LinearMap.id_apply]
  exact LinearMap.congr_fun h c

theorem revChain_zero (c : (integralSingularChains X).X 0) : revChain 0 c = c := by
  have h : (revChain (X := X) 0) = LinearMap.id := by
    apply revChain_ext
    intro σ
    rw [revChain_simplex, LinearMap.id_apply]
    have hτ : (singularReversal (TopCat.of X)).τ 0 σ = σ := by
      apply ((TopCat.of X).toSSetObjEquiv _).injective
      change ((TopCat.of X).toSSetObjEquiv _).toFun (((TopCat.of X).toSSetObjEquiv _).symm _) = _
      rw [Equiv.toFun_as_coe, Equiv.apply_symm_apply]
      ext t
      change ((TopCat.of X).toSSetObjEquiv _ σ) (t.map Fin.rev) = _
      congr 1
      exact Subsingleton.elim _ _
    rw [hτ]
    simp [revSignZ]
  rw [h, LinearMap.id_apply]

/-- The signed reversal is a chain map. -/
theorem d_revChain (n : ℕ) (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChains X).d (n + 1) n (revChain (n + 1) c) =
      revChain n ((integralSingularChains X).d (n + 1) n c) := by
  have h : ((integralSingularChains X).d (n + 1) n).hom.comp (revChain (n + 1)) =
      (revChain n).comp ((integralSingularChains X).d (n + 1) n).hom := by
    apply revChain_ext
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, revChain_simplex, map_zsmul]
    change revSignZ (n + 1) • (integralSingularChains X).d (n + 1) n
        (integralSimplexChain (n + 1) _) =
      revChain n ((integralSingularChains X).d (n + 1) n (integralSimplexChain (n + 1) σ))
    rw [integralSimplexChain_boundary, integralSimplexChain_boundary, map_sum]
    rw [smul_finset_sum]
    simp only [map_zsmul, revChain_simplex, (singularReversal (TopCat.of X)).τ_δ]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, smul_smul]
    congr 1
    have hj : (j.rev : ℕ) + (j : ℕ) = n + 1 := by
      rw [Fin.val_rev]
      omega
    have h2 : (-1 : ℤ) ^ (j : ℕ) * (-1) ^ (j : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h3 : (-1 : ℤ) ^ (j.rev : ℕ) = (-1) ^ (n + 1) * (-1) ^ (j : ℕ) := by
      calc (-1 : ℤ) ^ (j.rev : ℕ) = (-1) ^ (j.rev : ℕ) * ((-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) := by
            rw [h2, mul_one]
        _ = (-1) ^ ((j.rev : ℕ) + (j : ℕ)) * (-1) ^ (j : ℕ) := by rw [pow_add]; ring
        _ = _ := by rw [hj]
    rw [h3, show revSignZ (n + 1) = (-1) ^ (n + 1) * revSignZ n from rfl]
    have h4 : (-1 : ℤ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination ((-1 : ℤ) ^ (j : ℕ) * revSignZ n) * h4
  exact LinearMap.congr_fun h c

/-- The signed reversal is natural for continuous maps. -/
theorem revChain_map {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (c : (integralSingularChains X).X n) :
    (integralSingularChainMap f).f n (revChain n c) = revChain n ((integralSingularChainMap f).f n c) := by
  have h : ((integralSingularChainMap f).f n).hom.comp (revChain n) =
      (revChain n).comp ((integralSingularChainMap f).f n).hom := by
    apply revChain_ext
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, revChain_simplex, map_zsmul]
    change revSignZ n • (integralSingularChainMap f).f n (integralSimplexChain n _) =
      revChain n ((integralSingularChainMap f).f n (integralSimplexChain n σ))
    rw [integralSimplexChain_map, integralSimplexChain_map, revChain_simplex]
    rfl
  exact LinearMap.congr_fun h c

/-- Cochain reversal is adjoint to chain reversal across the integral and real models. -/
theorem ssetKronecker_revCochain (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of X)) k)
    (c : (integralSingularChains X).X k) :
    ssetKronecker _ k (revCochain (singularReversal (TopCat.of X)) k h) (intChainToReal k c) =
      ssetKronecker _ k h (intChainToReal k (revChain k c)) := by
  obtain ⟨p, rfl⟩ := (integralSingularChainRepr k X).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ z =>
    simp only [reprSymmSingle, map_zsmul]
    rw [revChain_simplex, map_zsmul, map_zsmul, intChainToReal_simplex, intChainToReal_simplex,
      ssetKronecker_ι, ssetKronecker_ι, revCochain_apply, revSign_eq_cast]
    ring

end SingularReversal

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial
open DifferentialGeometry.Topology

namespace IndexTheory.DeRham

section AcyclicModels

/-- The topological standard `n`-simplex, as a type. -/
abbrev topSimplex (n : ℕ) : Type := StdSimplex ℝ (Fin (n + 1))

/-- The identity singular simplex of the standard simplex. -/
def idSimplex (n : ℕ) : integralSingularSimplex n (topSimplex n) :=
  (integralSingularSimplexEquiv n (topSimplex n)).symm (ContinuousMap.id _)

theorem map_idSimplex {X : Type} [TopologicalSpace X] (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSimplexMap n (integralSingularSimplexEquiv n X σ) (idSimplex n) = σ := by
  apply (integralSingularSimplexEquiv n X).injective
  rw [integralSingularSimplexMap_apply, idSimplex, Equiv.apply_symm_apply]
  rfl

/-- The natural map `Cₙ(X) → Cₙ₊₁(X)` determined by a universal chain `t` on the standard
simplex: `σ ↦ σ_* t`. -/
def homotopyWith (n : ℕ) (t : (integralSingularChains (topSimplex n)).X (n + 1)) (X : Type)
    [TopologicalSpace X] :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X (n + 1) :=
  (integralSingularChainBasis n X).constr ℕ
    (fun σ => (integralSingularChainMap (integralSingularSimplexEquiv n X σ)).f (n + 1) t)

theorem homotopyWith_simplex (n : ℕ) (t : (integralSingularChains (topSimplex n)).X (n + 1))
    {X : Type} [TopologicalSpace X] (σ : integralSingularSimplex n X) :
    homotopyWith n t X (integralSimplexChain n σ) =
      (integralSingularChainMap (integralSingularSimplexEquiv n X σ)).f (n + 1) t := by
  rw [← integralSingularChainBasis_apply, homotopyWith, Module.Basis.constr_basis]

theorem chainMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (k : ℕ) (c : (integralSingularChains X).X k) :
    (integralSingularChainMap (g.comp f)).f k c =
      (integralSingularChainMap g).f k ((integralSingularChainMap f).f k c) := by
  rw [integralSingularChainMap_comp]
  rfl

theorem homotopyWith_map (n : ℕ) (t : (integralSingularChains (topSimplex n)).X (n + 1))
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    homotopyWith n t Y ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f (n + 1) (homotopyWith n t X c) := by
  have h : (homotopyWith n t Y).comp ((integralSingularChainMap f).f n).hom =
      ((integralSingularChainMap f).f (n + 1)).hom.comp (homotopyWith n t X) := by
    apply revChain_ext
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change homotopyWith n t Y ((integralSingularChainMap f).f n (integralSimplexChain n σ)) =
      (integralSingularChainMap f).f (n + 1) (homotopyWith n t X (integralSimplexChain n σ))
    rw [integralSimplexChain_map, homotopyWith_simplex, homotopyWith_simplex,
      integralSingularSimplexMap_apply, chainMap_comp_apply]
  exact LinearMap.congr_fun h c

/-- The identity simplex of the standard simplex, as a chain. -/
def idChain (n : ℕ) : (integralSingularChains (topSimplex n)).X n :=
  integralSimplexChain n (idSimplex n)

theorem chainMap_idChain {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : integralSingularSimplex n X) :
    (integralSingularChainMap (integralSingularSimplexEquiv n X σ)).f n (idChain n) =
      integralSimplexChain n σ := by
  rw [idChain, integralSimplexChain_map, map_idSimplex]

/-- The cycle to be filled at stage `n + 1`, given the universal chain `t` of stage `n`. -/
def reversalDefect (n : ℕ) (t : (integralSingularChains (topSimplex n)).X (n + 1)) :
    (integralSingularChains (topSimplex (n + 1))).X (n + 1) :=
  revChain (n + 1) (idChain (n + 1)) - idChain (n + 1) -
    homotopyWith n t (topSimplex (n + 1))
      ((integralSingularChains (topSimplex (n + 1))).d (n + 1) n (idChain (n + 1)))

open Classical in
/-- The universal chains of the natural homotopy between chain reversal and the identity,
constructed degreewise by filling cycles in the contractible standard simplex. -/
def reversalTheta (n : ℕ) : (integralSingularChains (topSimplex n)).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 =>
    if h : ∃ b : (integralSingularChains (topSimplex (n + 1))).X (n + 1 + 1),
        (integralSingularChains (topSimplex (n + 1))).d (n + 1 + 1) (n + 1) b =
          reversalDefect n (reversalTheta n) then Classical.choose h else 0

/-- The natural homotopy `D : Cₙ(X) → Cₙ₊₁(X)` between chain reversal and the identity. -/
def reversalHomotopy (n : ℕ) (X : Type) [TopologicalSpace X] :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X (n + 1) :=
  homotopyWith n (reversalTheta n) X

/-- The lower term of the homotopy relation: `0` in degree `0`, `D ∘ ∂` above. -/
def reversalLower (n : ℕ) (X : Type) [TopologicalSpace X] :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  match n with
  | 0 => 0
  | m + 1 => (reversalHomotopy m X).comp ((integralSingularChains X).d (m + 1) m).hom

theorem reversalLower_d (n : ℕ) {X : Type} [TopologicalSpace X]
    (c : (integralSingularChains X).X (n + 1)) :
    reversalLower n X ((integralSingularChains X).d (n + 1) n c) = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    change reversalHomotopy m X ((integralSingularChains X).d (m + 1) m
      ((integralSingularChains X).d (m + 1 + 1) (m + 1) c)) = 0
    rw [show (integralSingularChains X).d (m + 1) m
      ((integralSingularChains X).d (m + 1 + 1) (m + 1) c) = 0 from
        congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom
          ((integralSingularChains X).d_comp_d (m + 1 + 1) (m + 1) m)), map_zero]

theorem chainMap_d {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChains Y).d (n + 1) n ((integralSingularChainMap f).f (n + 1) c) =
      (integralSingularChainMap f).f n ((integralSingularChains X).d (n + 1) n c) :=
  congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom ((integralSingularChainMap f).comm (n + 1) n))

theorem reversalLower_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (c : (integralSingularChains X).X n) :
    reversalLower n Y ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f n (reversalLower n X c) := by
  cases n with
  | zero => simp [reversalLower]
  | succ m =>
    change reversalHomotopy m Y ((integralSingularChains Y).d (m + 1) m
      ((integralSingularChainMap f).f (m + 1) c)) =
      (integralSingularChainMap f).f (m + 1) (reversalHomotopy m X
        ((integralSingularChains X).d (m + 1) m c))
    rw [chainMap_d, reversalHomotopy, homotopyWith_map]
    rfl

private theorem dSucc_of_dPrev {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X j) :
    ∃ b' : C.X (m + 1), (C.d (m + 1) m).hom b' = (C.d j m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

/-- **Chain reversal is naturally homotopic to the identity**:
`∂ D + D ∂ = R - id` on singular chains of every space. -/
theorem d_reversalHomotopy (n : ℕ) : ∀ (X : Type) [TopologicalSpace X]
    (c : (integralSingularChains X).X n),
    (integralSingularChains X).d (n + 1) n (reversalHomotopy n X c) =
      revChain n c - c - reversalLower n X c := by
  induction n with
  | zero =>
    intro X _ c
    have h0 : reversalHomotopy 0 X c = 0 := by
      have : reversalHomotopy 0 X = 0 := by
        apply revChain_ext
        intro σ
        rw [reversalHomotopy, homotopyWith_simplex]
        change (integralSingularChainMap _).f (0 + 1) 0 = 0
        rw [map_zero]
      rw [this, LinearMap.zero_apply]
    rw [h0, map_zero, revChain_zero, sub_self, show reversalLower 0 X c = 0 from rfl, sub_zero]
  | succ n ih =>
    -- the defect is a cycle
    have hcyc : (integralSingularChains (topSimplex (n + 1))).d (n + 1) n
        (reversalDefect n (reversalTheta n)) = 0 := by
      rw [reversalDefect, map_sub, map_sub, d_revChain]
      have h1 := ih (topSimplex (n + 1))
        ((integralSingularChains (topSimplex (n + 1))).d (n + 1) n (idChain (n + 1)))
      rw [reversalLower_d] at h1
      change _ - _ - (integralSingularChains (topSimplex (n + 1))).d (n + 1) n
        (reversalHomotopy n (topSimplex (n + 1)) _) = 0
      rw [h1]
      abel
    -- it is a boundary, since the standard simplex is contractible
    have hex : ∃ b : (integralSingularChains (topSimplex (n + 1))).X (n + 1 + 1),
        (integralSingularChains (topSimplex (n + 1))).d (n + 1 + 1) (n + 1) b =
          reversalDefect n (reversalTheta n) := by
      have hmem : reversalDefect n (reversalTheta n) ∈
          LinearMap.ker ((integralSingularChains (topSimplex (n + 1))).sc (n + 1)).g.hom := by
        change ((integralSingularChains (topSimplex (n + 1))).d (n + 1)
          ((ComplexShape.down ℕ).next (n + 1))).hom _ = 0
        rw [ChainComplex.next_nat_succ]
        exact hcyc
      have hsub : Subsingleton
          ((integralSingularChains (topSimplex (n + 1))).sc (n + 1)).homology :=
        integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega)
          (topSimplex (n + 1))
      have h0 : moduleHomologyClass ((integralSingularChains (topSimplex (n + 1))).sc (n + 1))
          ⟨_, hmem⟩ = 0 := Subsingleton.elim _ _
      obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_zero_iff _ _).mp h0
      obtain ⟨b', hb'⟩ := dSucc_of_dPrev (C := integralSingularChains (topSimplex (n + 1)))
        (n + 1) _ (ChainComplex.prev ℕ (n + 1)) b
      exact ⟨b', hb'.trans hb⟩
    have htheta : (integralSingularChains (topSimplex (n + 1))).d (n + 1 + 1) (n + 1)
        (reversalTheta (n + 1)) = reversalDefect n (reversalTheta n) := by
      classical
      change (integralSingularChains (topSimplex (n + 1))).d (n + 1 + 1) (n + 1)
        (if h : _ then Classical.choose h else 0) = _
      split_ifs with h'
      · exact Classical.choose_spec h'
      · exact absurd hex h'
    intro X _ c
    have h : ((integralSingularChains X).d (n + 1 + 1) (n + 1)).hom.comp
        (reversalHomotopy (n + 1) X) =
        revChain (n + 1) - LinearMap.id - reversalLower (n + 1) X := by
      apply revChain_ext
      intro σ
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply]
      change (integralSingularChains X).d (n + 1 + 1) (n + 1)
        (homotopyWith (n + 1) (reversalTheta (n + 1)) X (integralSimplexChain (n + 1) σ)) = _
      rw [homotopyWith_simplex, chainMap_d, htheta, reversalDefect, map_sub, map_sub,
        revChain_map, ← chainMap_idChain (n + 1) σ]
      change _ = _ - _ - reversalHomotopy n X ((integralSingularChains X).d (n + 1) n _)
      rw [chainMap_d, reversalHomotopy, homotopyWith_map]
    exact LinearMap.congr_fun h c

end AcyclicModels

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory
open scoped Simplicial
open DifferentialGeometry.Topology

namespace IndexTheory.DeRham

section CochainHomotopy

variable {X : Type} [TopologicalSpace X]

theorem cochain_eq_kronecker {k : ℕ} (f : SSetCochain (TopCat.toSSet.obj (TopCat.of X)) k)
    (σ : integralSingularSimplex k X) :
    f σ = ssetKronecker _ k f (intChainToReal k (integralSimplexChain k σ)) := by
  rw [intChainToReal_simplex, ssetKronecker_ι, one_mul]

/-- The dual of the reversal homotopy on real cochains of a singular simplicial set. -/
def dualHomotopy (k : ℕ) :
    SSetCochain (TopCat.toSSet.obj (TopCat.of X)) (k + 1) →ₗ[ℝ]
      SSetCochain (TopCat.toSSet.obj (TopCat.of X)) k where
  toFun h σ := ssetKronecker _ (k + 1) h
    (intChainToReal (k + 1) (reversalHomotopy k X (integralSimplexChain k σ)))
  map_add' h h' := by
    funext σ
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' c h := by
    funext σ
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem dualHomotopy_apply (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of X)) (k + 1))
    (σ : integralSingularSimplex k X) :
    dualHomotopy k h σ = ssetKronecker _ (k + 1) h
      (intChainToReal (k + 1) (reversalHomotopy k X (integralSimplexChain k σ))) := rfl

theorem kronecker_dualHomotopy (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of X)) (k + 1))
    (c : (integralSingularChains X).X k) :
    ssetKronecker _ k (dualHomotopy k h) (intChainToReal k c) =
      ssetKronecker _ (k + 1) h (intChainToReal (k + 1) (reversalHomotopy k X c)) := by
  obtain ⟨p, rfl⟩ := (integralSingularChainRepr k X).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ z =>
    simp only [reprSymmSingle, map_zsmul]
    rw [← cochain_eq_kronecker, dualHomotopy_apply]

/-- **Real cochain reversal is homotopic to the identity**:
`R h - h = δ (D* h) + D* (δ h)` for cochains of positive degree. -/
theorem revCochain_sub_eq (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of X)) (k + 1)) :
    revCochain (singularReversal (TopCat.of X)) (k + 1) h - h =
      ssetCoboundary _ k (dualHomotopy k h) +
        dualHomotopy (k + 1) (ssetCoboundary _ (k + 1) h) := by
  funext σ
  rw [Pi.sub_apply, Pi.add_apply,
    cochain_eq_kronecker (revCochain (singularReversal (TopCat.of X)) (k + 1) h) σ,
    cochain_eq_kronecker h σ, ssetKronecker_revCochain, ← map_sub, ← map_sub]
  have hD := d_reversalHomotopy (k + 1) X (integralSimplexChain (k + 1) σ)
  have hsplit : revChain (k + 1) (integralSimplexChain (k + 1) σ) -
      integralSimplexChain (k + 1) σ =
      (integralSingularChains X).d (k + 1 + 1) (k + 1)
        (reversalHomotopy (k + 1) X (integralSimplexChain (k + 1) σ)) +
      reversalHomotopy k X ((integralSingularChains X).d (k + 1) k
        (integralSimplexChain (k + 1) σ)) := by
    rw [hD]
    change _ = _ - _ - reversalHomotopy k X _ + _
    abel
  rw [hsplit, map_add, map_add]
  have e1 : ssetKronecker _ (k + 1) h (intChainToReal (k + 1)
      ((integralSingularChains X).d (k + 1 + 1) (k + 1)
        (reversalHomotopy (k + 1) X (integralSimplexChain (k + 1) σ)))) =
      dualHomotopy (k + 1) (ssetCoboundary _ (k + 1) h) σ := by
    rw [dualHomotopy_apply, ssetKronecker_ssetCoboundary, intChainToReal_d]
  have e2 : ssetKronecker _ (k + 1) h (intChainToReal (k + 1) (reversalHomotopy k X
      ((integralSingularChains X).d (k + 1) k (integralSimplexChain (k + 1) σ)))) =
      ssetCoboundary _ k (dualHomotopy k h) σ := by
    rw [cochain_eq_kronecker (ssetCoboundary _ k (dualHomotopy k h)) σ,
      ssetKronecker_ssetCoboundary, intChainToReal_d, kronecker_dualHomotopy]
  rw [e1, e2, add_comm]

theorem revCochain_zero (h : SSetCochain (TopCat.toSSet.obj (TopCat.of X)) 0) :
    revCochain (singularReversal (TopCat.of X)) 0 h = h := by
  funext σ
  rw [cochain_eq_kronecker (revCochain (singularReversal (TopCat.of X)) 0 h) σ,
    ssetKronecker_revCochain, revChain_zero, ← cochain_eq_kronecker h σ]

end CochainHomotopy

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory
open scoped Simplicial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair

namespace IndexTheory.DeRham

section GradedCommutativity

variable {T : Type} [TopologicalSpace T]

/-- Real cochain reversal of the singular simplicial set fixes cohomology classes. -/
theorem ssetCocycleClass_revCochain (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) k).ker) :
    ssetCocycleClass k ⟨revCochain (singularReversal (TopCat.of T)) k α.val, by
      rw [LinearMap.mem_ker, coboundary_revCochain, LinearMap.mem_ker.mp α.property, map_zero]⟩ =
      ssetCocycleClass k α := by
  cases k with
  | zero =>
    congr 1
    exact Subtype.ext (revCochain_zero _)
  | succ j =>
    rw [ssetCocycleClass_eq_iff]
    refine ⟨dualHomotopy j α.val, ?_⟩
    change revCochain _ (j + 1) α.val - α.val = _
    rw [revCochain_sub_eq, LinearMap.mem_ker.mp α.property, map_zero, add_zero]

/-- **Graded commutativity of the real cup product** on the cohomology of a singular simplicial
set: `x ⌣ y = (-1)^(pq) y ⌣ x`. -/
theorem ssetCohomologyCup_comm (p q N : ℕ) (hN : p + q = N)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of T)) p)
    (y : ssetCohomology (TopCat.toSSet.obj (TopCat.of T)) q) :
    ssetCohomologyCup _ p q N hN x y =
      (-1 : ℝ) ^ (p * q) • ssetCohomologyCup _ q p N (by omega) y x := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  let R := singularReversal (TopCat.of T)
  have hRα : revCochain R p α.val ∈ (ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) p).ker := by
    rw [LinearMap.mem_ker, coboundary_revCochain, LinearMap.mem_ker.mp α.property, map_zero]
  have hRβ : revCochain R q β.val ∈ (ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) q).ker := by
    rw [LinearMap.mem_ker, coboundary_revCochain, LinearMap.mem_ker.mp β.property, map_zero]
  rw [ssetCohomologyCup_ssetCocycleClass, ← ssetCocycleClass_revCochain,
    ← ssetCocycleClass_revCochain q β, ← ssetCocycleClass_revCochain p α,
    ssetCohomologyCup_ssetCocycleClass, ← map_smul]
  congr 1
  apply Subtype.ext
  change revCochain R N (ssetCupTo N hN α.val β.val) =
    (-1 : ℝ) ^ (p * q) • ssetCupTo N _ (revCochain R q β.val) (revCochain R p α.val)
  exact revCochain_cup R p q N hN α.val β.val

variable (A : Set T)

/-- The inclusion of the singular simplicial set of `A` into that of `T`. -/
abbrev pairIncl : TopCat.toSSet.obj (TopCat.of A) ⟶ TopCat.toSSet.obj (TopCat.of T) :=
  (pair (TopCat.of T) A).hom

/-- A relative coboundary in degree `k` (zero in degree `0`). -/
def IsRelCob (k : ℕ) (x : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k) : Prop :=
  match k, x with
  | 0, x => x = 0
  | j + 1, x => ∃ b : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) j,
      ssetCochainPullback (pairIncl A) j b = 0 ∧ x = ssetCoboundary _ j b

/-- An absolute coboundary in degree `k` (zero in degree `0`). -/
def IsAbsCob (k : ℕ) (x : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k) : Prop :=
  match k, x with
  | 0, x => x = 0
  | j + 1, x => ∃ b : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) j,
      x = ssetCoboundary _ j b

private theorem chainπ_d_zero (P : SSetPair.{0}) (j : ℕ) (x : (ssetChains P.right).X (j + 1))
    (hx : (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) x ∈
      complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) :
    (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
      ((ssetChains P.right).d (j + 1) j x) = 0 := by
  rw [mem_complexCycles_succ] at hx
  have hc := congrArg (fun F => F x) (congrArg ModuleCat.Hom.hom
    ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1) j))
  change (P.chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) x) =
    (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j ((ssetChains P.right).d (j + 1) j x)
    at hc
  rw [← hc]
  exact hx

/-- A relative coboundary vanishes on relative cycles. -/
theorem kronecker_eq_zero_of_isRelCob (k : ℕ) (x : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k)
    (hx : IsRelCob A k x) (c : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X k)
    (hc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f k c ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) k) :
    ssetKronecker _ k x c = 0 := by
  cases k with
  | zero =>
    have hx0 : x = 0 := hx
    rw [hx0, map_zero, LinearMap.zero_apply]
  | succ j =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [ssetKronecker_ssetCoboundary]
    obtain ⟨a, ha⟩ := exists_chainComplexMap_of_chainComplexπ_eq_zero (pair (TopCat.of T) A) j _
      (chainπ_d_zero _ j c hc)
    have ha' : (SSet.chainComplexMap (pairIncl A) (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a =
        (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j c := ha
    have key := ssetKronecker_ssetCochainPullback (pairIncl A) j b a
    rw [← ha', ← key, hb, map_zero]
    rfl

/-- The dual reversal homotopy preserves relative cochains. -/
theorem dualHomotopy_relative (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) (k + 1))
    (hh : ssetCochainPullback (pairIncl A) (k + 1) h = 0) :
    ssetCochainPullback (pairIncl A) k (dualHomotopy k h) = 0 := by
  funext τ
  rw [ssetCochainPullback_apply, dualHomotopy_apply]
  have h1 : integralSimplexChain k ((pairIncl A).app _ τ) =
      (integralSingularChainMap (singularSubspaceInclusion A)).f k (integralSimplexChain k τ) := by
    rw [integralSimplexChain_map]
    rfl
  rw [h1, reversalHomotopy, homotopyWith_map, intChainToReal_map]
  have key := ssetKronecker_ssetCochainPullback (pairIncl A) (k + 1) h
    (intChainToReal (k + 1) (homotopyWith k (reversalTheta k) A (integralSimplexChain k τ)))
  change _ = (0 : ℝ)
  rw [show TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)) = pairIncl A from rfl,
    ← key, hh, map_zero]
  rfl

/-- Cochain reversal preserves relative cochains. -/
theorem revCochain_relative (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k)
    (hh : ssetCochainPullback (pairIncl A) k h = 0) :
    ssetCochainPullback (pairIncl A) k (revCochain (singularReversal (TopCat.of T)) k h) = 0 := by
  rw [← revCochain_pullback (singularReversal (TopCat.of A)) (singularReversal (TopCat.of T))
    (pairIncl A) (singularReversal_compatible _), hh, map_zero]

theorem isRelCob_revCochain_sub (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k)
    (hh : ssetCochainPullback (pairIncl A) k h = 0) (hz : ssetCoboundary _ k h = 0) :
    IsRelCob A k (revCochain (singularReversal (TopCat.of T)) k h - h) := by
  cases k with
  | zero =>
    change revCochain _ 0 h - h = 0
    rw [revCochain_zero, sub_self]
  | succ j =>
    refine ⟨dualHomotopy j h, dualHomotopy_relative A j h hh, ?_⟩
    rw [revCochain_sub_eq, hz, map_zero, add_zero]

theorem isAbsCob_revCochain_sub (k : ℕ) (h : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k)
    (hz : ssetCoboundary _ k h = 0) :
    IsAbsCob (T := T) k (revCochain (singularReversal (TopCat.of T)) k h - h) := by
  cases k with
  | zero =>
    change revCochain _ 0 h - h = 0
    rw [revCochain_zero, sub_self]
  | succ j =>
    refine ⟨dualHomotopy j h, ?_⟩
    rw [revCochain_sub_eq, hz, map_zero, add_zero]

theorem isRelCob_zero_cochain (k : ℕ) :
    IsRelCob A k (0 : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k) := by
  cases k with
  | zero => rfl
  | succ k => exact ⟨0, map_zero _, (map_zero _).symm⟩

theorem isRelCob_cup_left (p q N : ℕ) (hN : p + q = N)
    (x : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) p) (hx : IsAbsCob (T := T) p x)
    (y : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) q)
    (hy : ssetCochainPullback (pairIncl A) q y = 0) (hyz : ssetCoboundary _ q y = 0) :
    IsRelCob A N (ssetCupTo N hN x y) := by
  cases p with
  | zero =>
    have hx0 : x = 0 := hx
    rw [hx0, map_zero, LinearMap.zero_apply]
    exact isRelCob_zero_cochain A N
  | succ j =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨j + q, by omega⟩
    refine ⟨ssetCupTo M (by omega) a y, ?_, ?_⟩
    · rw [← ssetCupTo_ssetCochainPullback, hy, map_zero]
    · exact ssetCupTo_coboundary_left j q M (by omega) a y hyz

theorem isRelCob_cup_right (p q N : ℕ) (hN : q + p = N)
    (g : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) q) (hgz : ssetCoboundary _ q g = 0)
    (y : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) p) (hy : IsRelCob A p y) :
    IsRelCob A N (ssetCupTo N hN g y) := by
  cases p with
  | zero =>
    have hy0 : y = 0 := hy
    rw [hy0, map_zero]
    exact isRelCob_zero_cochain A N
  | succ j =>
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨q + j, by omega⟩
    refine ⟨(-1 : ℝ) ^ q • ssetCupTo M (by omega) g b, ?_, ?_⟩
    · rw [LinearMap.map_smul, ← ssetCupTo_ssetCochainPullback, hb, map_zero, smul_zero]
    · rw [LinearMap.map_smul]
      exact ssetCupTo_coboundary_right q j M (by omega) g hgz b

/-- **Graded commutativity against relative cycles.** For a relative cocycle `F` of degree `p`,
an absolute cocycle `G` of degree `q`, and a real relative cycle `c` of degree `p + q`,
`⟨F ⌣ G, c⟩ = (-1)^(pq) ⟨G ⌣ F, c⟩`. -/
theorem kronecker_cup_comm_of_relCycle (p q N : ℕ) (hN : p + q = N)
    (F : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) p)
    (hF : ssetCochainPullback (pairIncl A) p F = 0) (hFz : ssetCoboundary _ p F = 0)
    (G : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) q) (hGz : ssetCoboundary _ q G = 0)
    (c : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X N)
    (hc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f N c ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) N) :
    ssetKronecker _ N (ssetCupTo N hN F G) c =
      (-1 : ℝ) ^ (p * q) * ssetKronecker _ N (ssetCupTo N (by omega) G F) c := by
  let R := singularReversal (TopCat.of T)
  have hFG : ssetCochainPullback (pairIncl A) N (ssetCupTo N hN F G) = 0 := by
    rw [← ssetCupTo_ssetCochainPullback, hF, map_zero, LinearMap.zero_apply]
  have hFGz : ssetCoboundary _ N (ssetCupTo N hN F G) = 0 := ssetCupTo_cocycle p q N hN F G hFz hGz
  have h1 := kronecker_eq_zero_of_isRelCob A N _
    (isRelCob_revCochain_sub A N _ hFG hFGz) c hc
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [← h1, revCochain_cup R p q N hN F G, map_smul, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  have hRF := revCochain_relative A p F hF
  have hRFz : ssetCoboundary _ p (revCochain R p F) = 0 := by
    rw [coboundary_revCochain, hFz, map_zero]
  have e1 := kronecker_eq_zero_of_isRelCob A N _ (isRelCob_cup_left A q p N (by omega) _
    (isAbsCob_revCochain_sub q G hGz) _ hRF hRFz) c hc
  have e2 := kronecker_eq_zero_of_isRelCob A N _ (isRelCob_cup_right A p q N (by omega) G hGz _
    (isRelCob_revCochain_sub A p F hF hFz)) c hc
  rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply] at e1
  rw [map_sub, map_sub, LinearMap.sub_apply] at e2
  linear_combination e1 + e2

end GradedCommutativity

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory
open scoped Simplicial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair

namespace IndexTheory.DeRham

section LeftRadicalAllDegrees

variable {T : Type} [TopologicalSpace T]

private theorem dSuccOfDPrev {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X j) :
    ∃ b' : C.X (m + 1), (C.d (m + 1) m).hom b' = (C.d j m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

private theorem evalShortExact (A : Set T) (j : ℕ) :
    ((integralRelativeChainSequence A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j)).ShortExact :=
  (integralRelativeChainSequence_shortExact A).map_of_exact _

private theorem coboundary_intCochainToReal_eq_zero (k : ℕ)
    (φ : integralSingularCochain k T)
    (hφ : integralSingularCoboundary T k (k + 1) φ = 0) :
    ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) k (intCochainToReal k φ) = 0 := by
  funext σ
  have h := ssetKronecker_ssetCoboundary k (intCochainToReal k φ)
    (intChainToReal (k + 1) (integralSimplexChain (k + 1) σ))
  rw [intChainToReal_d, ssetKronecker_intCochainToReal, intChainToReal_simplex,
    ssetKronecker_ι, one_mul] at h
  rw [h]
  have h2 := LinearMap.congr_fun hφ (integralSimplexChain (k + 1) σ)
  change φ ((integralSingularChains T).d (k + 1) k (integralSimplexChain (k + 1) σ)) = 0 at h2
  rw [h2]
  simp

private theorem cocycle_closed (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains T).sc k).g.hom) :
    integralSingularCoboundary T k (k + 1) φ.val = 0 := by
  have h := φ.property
  change integralSingularCoboundary T k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem existsBoundaryAddSubspaceG (A : Set T) (k : ℕ)
    (c c' : (integralSingularChains T).X k)
    (hc : (integralRelativeChainSequence A).g.f k c ∈
      LinearMap.ker ((integralRelativeChains A).sc k).g.hom)
    (hc' : (integralRelativeChainSequence A).g.f k c' ∈
      LinearMap.ker ((integralRelativeChains A).sc k).g.hom)
    (h : moduleHomologyClass ((integralRelativeChains A).sc k) ⟨_, hc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc k) ⟨_, hc'⟩) :
    ∃ (bt : (integralSingularChains T).X (k + 1))
      (a : (integralSingularChains (A : Set T)).X k),
      c - c' = (integralSingularChains T).d (k + 1) k bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f k a := by
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_iff _ _ _).mp h
  obtain ⟨b', hb'⟩ := dSuccOfDPrev (C := integralRelativeChains A) k _
    (ChainComplex.prev ℕ k) b
  have hepi := (evalShortExact A (k + 1)).epi_g
  obtain ⟨b₀, hb₀⟩ := (ModuleCat.epi_iff_surjective _).mp hepi b'
  let bt : (integralSingularChains T).X (k + 1) := b₀
  have hbt : (integralRelativeChainSequence A).g.f (k + 1) bt = b' := hb₀
  have hcomm := congrArg (fun F => F bt) (congrArg ModuleCat.Hom.hom
    ((integralRelativeChainSequence A).g.comm (k + 1) k))
  change (integralRelativeChains A).d (k + 1) k
      ((integralRelativeChainSequence A).g.f (k + 1) bt) =
    (integralRelativeChainSequence A).g.f k
      ((integralSingularChains T).d (k + 1) k bt) at hcomm
  have hdiff : (integralRelativeChainSequence A).g.f k
      (c - c' - (integralSingularChains T).d (k + 1) k bt) = 0 := by
    erw [map_sub, map_sub, ← hcomm, hbt, hb']
    exact sub_eq_zero.mpr (by exact hb.symm)
  obtain ⟨a₀, ha₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (evalShortExact A k).exact _ hdiff
  refine ⟨bt, a₀, ?_⟩
  have ha : (integralSingularChainMap (singularSubspaceInclusion A)).f k a₀ =
      c - c' - (integralSingularChains T).d (k + 1) k bt := ha₀
  rw [ha]
  abel

private theorem kronEqOfHomologousG (A : Set T) (k : ℕ)
    (g : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) k)
    (hgz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) k g = 0)
    (hgrel : ssetCochainPullback (pairIncl A) k g = 0)
    (v w : (integralSingularChains T).X k) (bt : (integralSingularChains T).X (k + 1))
    (e : (integralSingularChains (A : Set T)).X k)
    (hbe : w - v = (integralSingularChains T).d (k + 1) k bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f k e) :
    ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) k g (intChainToReal k v) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) k g (intChainToReal k w) := by
  have hv : intChainToReal k v = intChainToReal k w -
      ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (k + 1) k (intChainToReal (k + 1) bt) +
      (SSet.chainComplexMap (pairIncl A) (ModuleCat.of ℝ (ULift.{0} ℝ))).f k
        (intChainToReal k e)) := by
    rw [intChainToReal_d]
    rw [show (SSet.chainComplexMap (pairIncl A) (ModuleCat.of ℝ (ULift.{0} ℝ))).f k
      (intChainToReal k e) = intChainToReal k
        ((integralSingularChainMap (singularSubspaceInclusion A)).f k e) from
      (intChainToReal_map k _ e).symm, ← map_add, ← hbe, map_sub, sub_sub_cancel]
  rw [hv]
  erw [map_sub, map_add]
  have hd0 : ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) k g
      ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (k + 1) k
        (intChainToReal (k + 1) bt)) = 0 := by
    have h1 := ssetKronecker_ssetCoboundary k g (intChainToReal (k + 1) bt)
    rw [hgz, map_zero, LinearMap.zero_apply] at h1
    exact h1.symm
  have he0 : ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) k g
      ((SSet.chainComplexMap (pairIncl A) (ModuleCat.of ℝ (ULift.{0} ℝ))).f k
        (intChainToReal k e)) = 0 := by
    have key := ssetKronecker_ssetCochainPullback (pairIncl A) k g (intChainToReal k e)
    rw [← key, hgrel, map_zero]
    rfl
  erw [hd0, he0]
  rw [add_zero, sub_zero]

private theorem existsCapHomologousG (A : Set T) (p q : ℕ)
    (c : (integralSingularChains T).X (q + p))
    (hc : (integralRelativeChainSequence A).g.f (q + p) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (q + p)).g.hom)
    (φ : LinearMap.ker ((integralSingularCochains T).sc q).g.hom)
    (vZ : (integralSingularChains T).X p)
    (hcZ : (integralRelativeChainSequence A).g.f p vZ ∈
      LinearMap.ker ((integralRelativeChains A).sc p).g.hom)
    (hβ : integralRelativeCohomologyCapProduct A q p
      (moduleHomologyClass ((integralSingularCochains T).sc q) φ)
      (moduleHomologyClass ((integralRelativeChains A).sc (q + p)) ⟨_, hc⟩) =
      moduleHomologyClass _ ⟨_, hcZ⟩) :
    ∃ (bt : (integralSingularChains T).X (p + 1))
      (e : (integralSingularChains (A : Set T)).X p),
      integralSingularCapProduct q p φ.val c - vZ =
        (integralSingularChains T).d (p + 1) p bt +
          (integralSingularChainMap (singularSubspaceInclusion A)).f p e := by
  rw [integralRelativeCohomologyCapProduct_class] at hβ
  have hcapcyc : (integralRelativeChainSequence A).g.f p
      (integralSingularCapProduct q p φ.val c) ∈
      LinearMap.ker ((integralRelativeChains A).sc p).g.hom := by
    have h := (integralRelativeCapCycleMap A q p φ ⟨_, hc⟩).property
    rw [integralRelativeCapCycleMap_apply] at h
    erw [integralRelativeCapProduct_π] at h
    exact h
  have hcl : moduleHomologyClass ((integralRelativeChains A).sc p) ⟨_, hcapcyc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc p) ⟨_, hcZ⟩ := by
    refine Eq.trans ?_ hβ
    congr 1
    apply Subtype.ext
    rw [integralRelativeCapCycleMap_apply]
    erw [integralRelativeCapProduct_π]
  exact existsBoundaryAddSubspaceG A p _ _ hcapcyc hcZ hcl

private theorem relativeEvalG (A : Set T) (k : ℕ)
    (f : (ssetRelativeCoboundary (pair (TopCat.of T) A) k).ker)
    (v : (integralSingularChains T).X k)
    (hcyc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f k
        (intChainToReal k v) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) k) :
    ssetRelativeKroneckerPairing _ k (ssetRelativeCocycleClass _ k f)
        (complexCycleClass _ k ⟨_, hcyc⟩) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) k f.val.val (intChainToReal k v) := by
  rw [ssetRelativeKroneckerPairing_apply]
  exact ssetRelativeKronecker_projection _ k _ _

private theorem lefschetzEvalG (A : Set T) (p q N : ℕ) (hN : p + q = N)
    (f : (ssetRelativeCoboundary (pair (TopCat.of T) A) p).ker)
    (φℝ : (ssetCoboundary (pair (TopCat.of T) A).right q).ker)
    (c : (integralSingularChains T).X N)
    (hcℝ : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f N
        (intChainToReal N c) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) N) :
    ssetLefschetzPairing (pair (TopCat.of T) A) p q N hN
        (complexCycleClass _ N ⟨_, hcℝ⟩) (ssetRelativeCocycleClass _ p f)
        (ssetCocycleClass q φℝ) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) N
        (ssetCupTo N hN f.val.val φℝ.val) (intChainToReal N c) := by
  rw [ssetLefschetzPairing_apply, ssetRelativeCohomologyCup_class,
    ssetRelativeKroneckerPairing_apply]
  exact ssetRelativeKronecker_projection _ N _ _

private theorem mem_ker_sc_zero (A : Set T) (v : (integralSingularChains T).X 0) :
    (integralRelativeChainSequence A).g.f 0 v ∈
      LinearMap.ker ((integralRelativeChains A).sc 0).g.hom := by
  change ((integralRelativeChains A).d 0 ((ComplexShape.down ℕ).next 0)).hom _ = 0
  rw [ChainComplex.next_nat_zero, (integralRelativeChains A).shape 0 0 (by simp)]
  rfl

private theorem mem_complexCycles_zero (A : Set T) (x : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X 0) :
    ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f 0 x ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) 0 := by
  change ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d 0
    ((ComplexShape.down ℕ).next 0) _ = 0
  rw [ChainComplex.next_nat_zero,
    ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).shape 0 0 (by simp)]
  rfl

/-- In degree zero a real relative class pairing to zero with every integral relative cycle is
zero. -/
private theorem relDetectZero (A : Set T) (x : ssetRelativeCohomology (pair (TopCat.of T) A) 0)
    (h : ∀ vZ : (integralSingularChains T).X 0,
      ssetRelativeKroneckerPairing _ 0 x
        (complexCycleClass _ 0 ⟨_, mem_complexCycles_zero A (intChainToReal 0 vZ)⟩) = 0) :
    x = 0 := by
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective _ 0 x
  have hf : f = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext σ
    have h1 := h (integralSimplexChain 0 σ)
    rw [relativeEvalG A 0 f _ (mem_complexCycles_zero A _)] at h1
    exact (cochain_eq_kronecker (X := T)
      (f.val.val : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) 0) σ).trans h1
  rw [hf, map_zero]

/-- **Left radical of the real Lefschetz pairing in every degree.** Let `c` be an integral
relative cycle of `(T, A)` in degree `N = p + q`. If every integral relative class in
`H_p(T, A; ℤ)` is a cap product `β ⌢ [c]` with `β ∈ H^q(T; ℤ)` (Lefschetz duality, second form),
then a real class `x ∈ H^p(T, A; ℝ)` with `⟨x ⌣ y, [c]⟩ = 0` for all `y ∈ H^q(T; ℝ)` is zero. -/
theorem ker_ssetLefschetzPairing_eq_bot_of_surjective_cap (A : Set T) (p q N : ℕ)
    (hN : p + q = N) (hN' : q + p = N) (c : (integralSingularChains T).X N)
    (hc : (integralRelativeChainSequence A).g.f N c ∈
      LinearMap.ker ((integralRelativeChains A).sc N).g.hom)
    (hcℝ : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f N
        (intChainToReal N c) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) N)
    (hΨ : Function.Surjective (fun β : integralSingularCohomology q T =>
      integralRelativeCohomologyCapProduct A q p β
        ((eqToHom (congrArg (fun k => integralRelativeHomology k A) hN'.symm))
          (moduleHomologyClass ((integralRelativeChains A).sc N) ⟨_, hc⟩)))) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of T) A) p q N hN
      (complexCycleClass _ N ⟨_, hcℝ⟩)) = ⊥ := by
  subst hN'
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective _ p x
  let g : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) p := f.val.val
  have hgz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) p g = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp f.property)
  have hgrel : ssetCochainPullback (pairIncl A) p g = 0 := f.val.property
  have key : ∀ (vZ : (integralSingularChains T).X p)
      (hcZ : (integralRelativeChainSequence A).g.f p vZ ∈
        LinearMap.ker ((integralRelativeChains A).sc p).g.hom),
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) p g (intChainToReal p vZ) = 0 := by
    intro vZ hcZ
    obtain ⟨β, hβ⟩ := hΨ (moduleHomologyClass _ ⟨_, hcZ⟩)
    obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains T).sc q) β
    have hβ' : integralRelativeCohomologyCapProduct A q p
        (moduleHomologyClass ((integralSingularCochains T).sc q) φ)
        (moduleHomologyClass ((integralRelativeChains A).sc (q + p)) ⟨_, hc⟩) =
        moduleHomologyClass _ ⟨_, hcZ⟩ := hβ
    obtain ⟨bt, e, hbe⟩ := existsCapHomologousG A p q c hc φ vZ hcZ hβ'
    rw [kronEqOfHomologousG A p g hgz hgrel vZ _ bt e hbe,
      ← ssetKronecker_cup_intChainToReal q p φ.val g c]
    let φℝ : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) q := intCochainToReal q φ.val
    have hφz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) q φℝ = 0 :=
      coboundary_intCochainToReal_eq_zero q φ.val (cocycle_closed q φ)
    have hcomm := kronecker_cup_comm_of_relCycle A p q (q + p) hN g hgrel hgz φℝ hφz
      (intChainToReal (q + p) c) hcℝ
    have hpair := LinearMap.congr_fun (LinearMap.mem_ker.mp hx)
      (ssetCocycleClass q (⟨φℝ, LinearMap.mem_ker.mpr hφz⟩ :
        (ssetCoboundary (pair (TopCat.of T) A).right q).ker))
    rw [lefschetzEvalG A p q (q + p) hN f _ c hcℝ, LinearMap.zero_apply] at hpair
    change ssetKronecker _ (q + p) (ssetCupTo (q + p) _ φℝ g) (intChainToReal (q + p) c) = 0
    have hpair' : ssetKronecker _ (q + p) (ssetCupTo (q + p) hN g φℝ)
        (intChainToReal (q + p) c) = 0 := hpair
    rw [hpair'] at hcomm
    have hsq : ((-1 : ℝ) ^ (p * q)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hcomm.symm).resolve_left hsq
  cases p with
  | zero =>
    apply relDetectZero A
    intro vZ
    rw [relativeEvalG]
    exact key vZ (mem_ker_sc_zero A vZ)
  | succ j =>
    apply ssetRelativeCohomology_eq_zero_of_integral_cycles A j
    intro vZ aZ hd hcyc
    rw [relativeEvalG]
    exact key vZ (integralRelativeCycle_of_d_eq A j vZ aZ hd)

end LeftRadicalAllDegrees

end IndexTheory.DeRham

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open _root_.Topology

namespace IndexTheory.Topology

section EmptyHomology

/-- The singular homology of an empty space vanishes in every degree. -/
theorem integralSingularHomology_subsingleton_of_isEmpty (k : ℕ) (Y : Type) [TopologicalSpace Y]
    [IsEmpty Y] : Subsingleton (integralSingularHomology k Y) := by
  have hs : IsEmpty (integralSingularSimplex k Y) := by
    refine ⟨fun σ => ?_⟩
    obtain ⟨t⟩ : Nonempty (Convexity.StdSimplex ℝ (Fin (k + 1))) := inferInstance
    exact IsEmpty.false (integralSingularSimplexEquiv k Y σ t)
  have hc : Subsingleton ((integralSingularChains Y).X k) :=
    (integralSingularChainRepr k Y).toEquiv.subsingleton
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains Y).sc k) a
  obtain ⟨y, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains Y).sc k) b
  congr 1
  exact Subtype.ext (hc.elim (x.val : (integralSingularChains Y).X k) y.val)

end EmptyHomology

section BoundaryDualityAllDegrees

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- **Poincaré duality of the boundary (surjective half), all degrees.** For a compact manifold
with boundary of dimension `n + 1 ≥ 2` and `μ ∈ H_{n+1}(M, ∂M; ℤ)` generating the local homology
at interior points, capping with `∂μ` maps `Hʲ(∂M; ℤ)` onto `H_m(∂M; ℤ)` for `j + m = n`. -/
theorem surjective_cap_connecting_boundary_of_ne_zero (j m : ℕ) (hjm : j + m = n) (hn : n ≠ 0)
    (μ : integralRelativeHomology (j + m + 1) ((𝓡∂ (n + 1)).boundary M))
    (hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (j + m + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) μ)) :
    Function.Surjective (fun z : integralSingularCohomology j ((𝓡∂ (n + 1)).boundary M) =>
      integralSingularCohomologyCapProduct j m z
        (integralRelativeConnecting (j + m) ((𝓡∂ (n + 1)).boundary M) μ)) := by
  intro w
  have hN : j + m ≠ 0 := by omega
  rcases ((𝓡∂ (n + 1)).boundary M).eq_empty_or_nonempty with hA | ⟨p₀, hp₀⟩
  · have : IsEmpty ((𝓡∂ (n + 1)).boundary M : Set M) := Set.isEmpty_coe_sort.mpr hA
    have := integralSingularHomology_subsingleton_of_isEmpty m
      ((𝓡∂ (n + 1)).boundary M : Set M)
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨r, -, hrzero, a, ha, c, hc, hc0, hcr, hrange⟩ :=
    exists_definingFunction_boundary_collar (n := n) (M := M)
  have hrz : ∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M := hrzero
  obtain ⟨μX, hμX⟩ := (bijective_slab_relativeHomologyMap r ha c hc hcr hrange hrz
    (j + m + 1)).2 (integralRelativeHomologyMap (j + m + 1) (ContinuousMap.id M)
      (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M)
        (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => Or.inl hx) μ)
  obtain ⟨O, ⟨φ⟩⟩ := exists_slab_homeomorph_interior r ha c hc hcr hrange hrz
  let _ := IndexTheory.DeRham.boundaryComplChartedSpace (n := n) (M := M)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
      ((slabEnds (n := n) (M := M) a)ᶜ : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a)) :=
    φ.symm.chartedSpace
  have hgenX := slab_localGenerator r c hc hcr hrange hrz (j + m + 1) μ hgen μX hμX
  have hΦ := surjective_integralRelativeCohomologyCapToAbsolute_of_interior
    (E := EuclideanSpace ℝ (Fin (n + 1))) (isClosed_slabEnds a) (j + 1) m
    (by rw [finrank_euclideanSpace_fin]; omega)
    ((eqToHom (congrArg (fun k => integralRelativeHomology k (slabEnds (n := n) (M := M) a))
      (show j + m + 1 = (j + 1) + m by omega))) μX)
    (fun q hq => generator_eqToHom (show j + m + 1 = (j + 1) + m by omega) μX q hq (hgenX q hq))
    (surjective_slab_interior_homologyMap ha m)
  let e₀ : C(((𝓡∂ (n + 1)).boundary M : Set M), slabEnds (n := n) (M := M) a) :=
    ⟨fun p => ⟨(boundaryToBM p, ⟨0, le_rfl, ha.le⟩), Or.inl rfl⟩, by fun_prop⟩
  obtain ⟨ξ, hξ⟩ := hΦ (integralSingularHomologyMap m
    ((singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp e₀) w)
  have hξ0 : integralRelativeToAbsoluteCohomology (j + 1) (slabEnds (n := n) (M := M) a) ξ = 0 := by
    apply injective_slab_restrictCohomology ha (j + 1)
    rw [map_zero]
    exact (integralRelativeCohomology_exact_absolute (j + 1) (slabEnds a)).apply_apply_eq_zero ξ
  obtain ⟨zh, rfl⟩ := (integralRelativeCohomology_exact_relative j (slabEnds a) ξ).mp hξ0
  have h3 := integralRelativeCohomologyCapToAbsolute_connecting (slabEnds (n := n) (M := M) a)
    j m zh μX
  have hξ' : integralRelativeCohomologyCapToAbsolute (slabEnds (n := n) (M := M) a) (j + 1) m
      (integralRelativeCohomologyConnecting j (slabEnds a) zh)
      ((eqToHom (congrArg (fun k => integralRelativeHomology k (slabEnds (n := n) (M := M) a))
        (show j + m + 1 = (j + 1) + m by omega))) μX) =
      integralSingularHomologyMap m
        ((singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp e₀) w := hξ
  rw [h3] at hξ'
  obtain ⟨x₀, x₁, hsplit⟩ := exists_eq_add_of_closed_cover' (nearEnd (n := n) (M := M) a)
    (farEnd a) (isClosed_nearEnd a) (isClosed_farEnd a) (disjoint_nearEnd_farEnd ha)
    (nearEnd_union_farEnd a) (j + m) hN
    (integralRelativeConnecting (j + m) (slabEnds (n := n) (M := M) a) μX)
  have hnear := nearEnd_connecting_eq r ha c hc0 hcr hrz (j + m) hN ⟨p₀, hp₀⟩ μ μX hμX x₀ x₁
    hsplit
  obtain ⟨z₀, hz₀⟩ := (bijective_nearEnd_cohomology (n := n) (M := M) ha j).2
    (integralSingularCohomologyMap j (singularSubspaceInclusion (nearEnd a)) zh)
  obtain ⟨z₁, hz₁⟩ := (bijective_farEnd_cohomology (n := n) (M := M) ha j).2
    (integralSingularCohomologyMap j (singularSubspaceInclusion (farEnd a)) zh)
  have hP : integralSingularHomologyMap (j + m) (endsProj (n := n) (M := M) a)
      (integralSingularHomologyMap (j + m) (singularSubspaceInclusion (nearEnd a)) x₀ +
        integralSingularHomologyMap (j + m) (singularSubspaceInclusion (farEnd a)) x₁) = 0 := by
    rw [← hsplit, show endsProj (n := n) (M := M) a =
      (slabProj a).comp (singularSubspaceInclusion (slabEnds a)) from rfl,
      integralSingularHomologyMap_comp, LinearMap.comp_apply,
      (integralRelative_exact_subspace (j + m) (slabEnds a)).apply_apply_eq_zero, map_zero]
  have hsf := cap_split_formula (nearEnd (n := n) (M := M) a) (farEnd a) (endsProj a) j m x₀ x₁
    hP zh z₀ z₁ hz₀ hz₁
  refine ⟨z₀ - z₁, ?_⟩
  change integralSingularCohomologyCapProduct j m (z₀ - z₁)
    (integralRelativeConnecting (j + m) ((𝓡∂ (n + 1)).boundary M) μ) = w
  rw [← hnear, ← hsf, ← hsplit, show endsProj (n := n) (M := M) a =
    (slabProj a).comp (singularSubspaceInclusion (slabEnds a)) from rfl,
    integralSingularHomologyMap_comp, LinearMap.comp_apply, hξ', ← LinearMap.comp_apply,
    ← integralSingularHomologyMap_comp]
  have hid : (slabProj (n := n) (M := M) a).comp
      ((singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp e₀) =
      ContinuousMap.id _ := by
    ext p
    rfl
  rw [hid, integralSingularHomologyMap_id, LinearMap.id_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- In degree zero every relative homology class comes from an absolute one. -/
theorem surjective_integralAbsoluteToRelative_zero {X : Type} [TopologicalSpace X] (A : Set X) :
    Function.Surjective (integralAbsoluteToRelative 0 A) := by
  intro ζ
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc 0) ζ
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).mp
    ((integralRelativeChainSequence_shortExact A).map_of_exact
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0)).epi_g z.val
  have hcz : c ∈ LinearMap.ker ((integralSingularChains X).sc 0).g.hom := by
    change ((integralSingularChains X).d 0 ((ComplexShape.down ℕ).next 0)).hom c = 0
    rw [ChainComplex.next_nat_zero, (integralSingularChains X).shape 0 0 (by simp)]
    rfl
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).map
    (integralRelativeChainSequence A).g
  refine ⟨moduleHomologyClass ((integralSingularChains X).sc 0) ⟨c, hcz⟩, ?_⟩
  have h := moduleHomologyClass_map Q ⟨c, hcz⟩
  change integralAbsoluteToRelative 0 A _ = _ at h
  refine h.trans ?_
  congr 1
  exact Subtype.ext hc

/-- **Lefschetz duality, second form (surjective half), in every degree.** For a compact manifold
with boundary of dimension `n + 1 ≥ 2` and `μ ∈ H_{q+p}(M, ∂M; ℤ)` (`p + q = n + 1`) generating the
local homology at interior points, capping with `μ` maps `H^q(M; ℤ)` onto `H_p(M, ∂M; ℤ)`. -/
theorem surjective_secondForm_boundary (p q : ℕ) (hpq : q + p = n + 1) (hn : n ≠ 0)
    (μ : integralRelativeHomology (q + p) ((𝓡∂ (n + 1)).boundary M))
    (hgen : ∀ (x : M) (hx : x ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (q + p) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x}ᶜ : Set M) from
          fun _y hy hyx => hx ((mem_singleton_iff.mp hyx) ▸ hy)) μ)) :
    Function.Surjective (fun β : integralSingularCohomology q M =>
      integralRelativeCohomologyCapProduct ((𝓡∂ (n + 1)).boundary M) q p β μ) := by
  cases p with
  | zero =>
    intro ζ
    obtain ⟨w, rfl⟩ := surjective_integralAbsoluteToRelative_zero _ ζ
    obtain ⟨α, rfl⟩ := (IndexTheory.DeRham.bijective_integralRelativeCohomologyCapToAbsolute_boundary
      (n := n) q 0 hpq μ hgen).2 w
    refine ⟨integralRelativeToAbsoluteCohomology q _ α, ?_⟩
    exact (integralRelativeCohomologyCapToAbsolute_project _ q 0 α μ).symm
  | succ j =>
    have hΦ : Function.Surjective (fun α : integralRelativeCohomology q ((𝓡∂ (n + 1)).boundary M) =>
        integralRelativeCohomologyCapToAbsolute _ q (j + 1) α μ) :=
      (IndexTheory.DeRham.bijective_integralRelativeCohomologyCapToAbsolute_boundary
        (n := n) q (j + 1) hpq μ hgen).2
    have hΦ' : Function.Injective
        (fun α : integralRelativeCohomology (q + 1) ((𝓡∂ (n + 1)).boundary M) =>
          integralRelativeCohomologyCapToAbsolute _ (q + 1) j α
            ((eqToHom (congrArg (fun k => integralRelativeHomology k ((𝓡∂ (n + 1)).boundary M))
              (show q + j + 1 = (q + 1) + j by omega))) μ)) :=
      (IndexTheory.DeRham.bijective_integralRelativeCohomologyCapToAbsolute_boundary
        (n := n) (q + 1) j (by omega) _
        (fun x hx => generator_eqToHom (show q + j + 1 = (q + 1) + j by omega) μ x hx
          (hgen x hx))).1
    have hΘ := surjective_cap_connecting_boundary_of_ne_zero (n := n) (M := M) q j (by omega) hn
      μ hgen
    exact surjective_integralRelativeCohomologyCapProduct_of_ladder _ q j μ hΦ hΦ' hΘ

end BoundaryDualityAllDegrees

end IndexTheory.Topology

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section LefschetzPerfectAll

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

private theorem kerFlipG (p q N : ℕ) (hN : p + q = N) (hNn : N = n + 1)
    (c : (integralSingularChains M).X N)
    (hc : (integralRelativeChainSequence ((𝓡∂ (n + 1)).boundary M)).g.f N c ∈
      LinearMap.ker ((integralRelativeChains ((𝓡∂ (n + 1)).boundary M)).sc N).g.hom)
    (hcℝ : ((pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f N (intChainToReal N c) ∈
      complexCycles ((pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) N)
    (hgen : ∀ (x : M) (hx : x ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap N (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x}ᶜ : Set M) from
          fun _y hy hyx => hx ((mem_singleton_iff.mp hyx) ▸ hy))
        (moduleHomologyClass ((integralRelativeChains ((𝓡∂ (n + 1)).boundary M)).sc N)
          ⟨_, hc⟩))) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)) p q N hN
      (complexCycleClass _ N ⟨_, hcℝ⟩)).flip = ⊥ := by
  subst hN
  exact ker_flip_ssetLefschetzPairing_boundary_eq_bot (n := n) p q hNn c hc hcℝ hgen

/-- **The real Lefschetz pairing is perfect in every degree.** For a compact oriented smooth
manifold `M` with boundary of dimension `n + 1 ≥ 2` and `p + q = n + 1`, both radicals of
`(x, y) ↦ ⟨x ⌣ y, [M, ∂M]_ℝ⟩` on `H^p(M, ∂M; ℝ) × H^q(M; ℝ)` vanish. -/
theorem ssetLefschetzPairing_realRelativeFundamentalClass_radicals_eq_bot_of_add_eq
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) (hn : n ≠ 0) (p q : ℕ)
    (hpq : p + q = n + 1) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)) p q
        (n + 1) hpq (realRelativeFundamentalClass o)) = ⊥ ∧
      LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)) p q
        (n + 1) hpq (realRelativeFundamentalClass o)).flip = ⊥ := by
  set μ := IndexTheory.Topology.integralRelativeFundamentalClass (n := n) o with hμdef
  have hgen := IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := n) o
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep ((𝓡∂ (n + 1)).boundary M) n μ
  have hreal : realRelativeFundamentalClass o = complexCycleClass _ (n + 1) ⟨_, hcℝ⟩ :=
    realRelativeClass_eq _ n μ c hc hcℝ hclass
  rw [hreal]
  refine ⟨?_, ?_⟩
  · refine ker_ssetLefschetzPairing_eq_bot_of_surjective_cap _ p q (n + 1) hpq (by omega) c hc
      hcℝ ?_
    rw [hclass]
    exact IndexTheory.Topology.surjective_secondForm_boundary (n := n) p q (by omega) hn _
      (fun x hx => IndexTheory.Topology.generator_eqToHom (show n + 1 = q + p by omega) μ x hx
        (hgen x hx))
  · refine kerFlipG p q (n + 1) hpq rfl c hc hcℝ ?_
    intro x hx
    rw [hclass]
    exact hgen x hx

end LefschetzPerfectAll

end IndexTheory.DeRham

end

noncomputable section

open CategoryTheory
open scoped Simplicial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair

namespace IndexTheory.DeRham

section RelativeGradedCommutativity

variable {T : Type} [TopologicalSpace T] (A : Set T)

/-- The relative cocycle `g ⌣ f` of an absolute cocycle `g` and a relative cocycle `f`. -/
def absRelCupCocycle (q p N : ℕ) (hN : q + p = N)
    (g : (ssetCoboundary (pair (TopCat.of T) A).right q).ker)
    (f : (ssetRelativeCoboundary (pair (TopCat.of T) A) p).ker) :
    (ssetRelativeCoboundary (pair (TopCat.of T) A) N).ker :=
  ⟨⟨ssetCupTo N hN g.val f.val.val, by
      rw [mem_ssetRelativeCochains, ← ssetCupTo_ssetCochainPullback]
      rw [show ssetCochainPullback (pair (TopCat.of T) A).hom p f.val.val = 0 from f.val.property,
        map_zero]⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [ssetRelativeCoboundary_coe]
    exact ssetCupTo_cocycle q p N hN g.val f.val.val (LinearMap.mem_ker.mp g.property)
      (congrArg Subtype.val (LinearMap.mem_ker.mp f.property))⟩

/-- **Graded commutativity of the relative–absolute cup product**: in `H^{p+q}(T, A; ℝ)`,
`x ⌣ y = (-1)^(pq) y ⌣ x` for a relative class `x` and an absolute class `y`. -/
theorem ssetRelativeCohomologyCup_comm (p q N : ℕ) (hN : p + q = N) (hN' : q + p = N)
    (f : (ssetRelativeCoboundary (pair (TopCat.of T) A) p).ker)
    (g : (ssetCoboundary (pair (TopCat.of T) A).right q).ker) :
    ssetRelativeCohomologyCup _ p q N hN (ssetRelativeCocycleClass _ p f) (ssetCocycleClass q g) =
      (-1 : ℝ) ^ (p * q) •
        ssetRelativeCocycleClass _ N (absRelCupCocycle A q p N hN' g f) := by
  apply ssetRelativeKroneckerPairing_injective
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ N y
  obtain ⟨c, hcz⟩ := (ModuleCat.epi_iff_surjective
    (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f N)).mp
      inferInstance z.val
  have hc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f N c ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) N :=
    hcz ▸ z.property
  have hz : z = ⟨_, hc⟩ := Subtype.ext hcz.symm
  rw [hz, ssetRelativeCohomologyCup_class, map_smul, LinearMap.smul_apply,
    ssetRelativeKroneckerPairing_apply, ssetRelativeKroneckerPairing_apply]
  erw [ssetRelativeKronecker_projection, ssetRelativeKronecker_projection]
  exact kronecker_cup_comm_of_relCycle A p q N hN f.val.val f.val.property
    (congrArg Subtype.val (LinearMap.mem_ker.mp f.property)) g.val
    (LinearMap.mem_ker.mp g.property) c hc

end RelativeGradedCommutativity

end IndexTheory.DeRham

end
