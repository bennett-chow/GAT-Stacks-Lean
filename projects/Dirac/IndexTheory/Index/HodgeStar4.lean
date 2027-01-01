import IndexTheory.Index.TwoFormCoordinates4
import IndexTheory.Index.SignatureCurvature4
import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The actual Hodge star in an oriented four-dimensional orthonormal frame

This file uses mathlib's `exteriorPower.hodgeStar`, with positive volume on
`e₀ ∧ e₁ ∧ e₂ ∧ e₃`, and the existing PC/GC exterior metric and musical map.
It does not introduce a separate smooth Hodge-star construction.
-/

noncomputable section
namespace IndexTheory.Index.HodgeStar4
open scoped BigOperators RealInnerProductSpace
open TwoFormRepresentation4
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Increasing pairs, now as the actual exterior-basis index type. -/
def pairIndex : Fin 6 ≃ Set.powersetCard (Fin 4) 2 :=
  Equiv.ofBijective
    ![⟨{0, 1}, by simp [Set.powersetCard]⟩, ⟨{0, 2}, by simp [Set.powersetCard]⟩, ⟨{0, 3}, by simp [Set.powersetCard]⟩,
      ⟨{1, 2}, by simp [Set.powersetCard]⟩, ⟨{1, 3}, by simp [Set.powersetCard]⟩, ⟨{2, 3}, by simp [Set.powersetCard]⟩]
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨by decide, ?_⟩
      rw [← Nat.card_eq_fintype_card (α := Set.powersetCard (Fin 4) 2),
        Set.powersetCard.card]
      norm_num [Nat.card_eq_fintype_card, Nat.choose])

private def pairComplement : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]

private def pairEmbedding (p : Fin 6) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![pairFirst p, pairSecond p] (by
    intro i j hij
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      simp_all [pairFirst, pairSecond])

private theorem pairIndex_eq (p : Fin 6) :
    pairIndex p = Set.powersetCard.ofFinEmbEquiv (pairEmbedding p) := by
  fin_cases p <;> decide

private theorem pairIndex_orderEmb (p : Fin 6) :
    (pairIndex p).val.orderEmbOfFin (pairIndex p).property = pairEmbedding p := by
  change Set.powersetCard.ofFinEmbEquiv.symm (pairIndex p) = _
  rw [pairIndex_eq, Equiv.symm_apply_apply]

private theorem pair_disjoint (p : Fin 6) :
    Disjoint (pairIndex p).val (pairIndex (pairComplement p)).val := by
  fin_cases p <;> decide

private theorem perm_castAdd (s t : Set.powersetCard (Fin 4) 2)
    (h : Disjoint s.val t.val) (i : Fin 2) :
    (Set.powersetCard.permOfDisjoint h) (i.castAdd 2) =
      s.val.orderEmbOfFin (Set.powersetCard.card_eq s) i := by
  apply Fin.ext
  unfold Set.powersetCard.permOfDisjoint
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  change (((s.val.disjUnion t.val h).orderIsoOfFin
      (by simp only [Finset.card_disjUnion, Set.powersetCard.card_eq])).symm
    (Equiv.Finset.disjUnionEquiv _ _ h
      (Sum.inl (s.val.orderIsoOfFin (Set.powersetCard.card_eq s) i)))).val = _
  rw [Equiv.Finset.disjUnionEquiv_inl, Finset.orderIsoOfFin_symm_apply]
  have hu : s.val.disjUnion t.val h = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp only [Finset.card_disjUnion, Set.powersetCard.card_eq, Fintype.card_fin]
  simp only [Finset.coe_orderIsoOfFin_apply]
  rw [hu, Fin.sort_univ, List.idxOf_finRange]

private theorem perm_natAdd (s t : Set.powersetCard (Fin 4) 2)
    (h : Disjoint s.val t.val) (i : Fin 2) :
    (Set.powersetCard.permOfDisjoint h) (i.natAdd 2) =
      t.val.orderEmbOfFin (Set.powersetCard.card_eq t) i := by
  apply Fin.ext
  unfold Set.powersetCard.permOfDisjoint
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  change (((s.val.disjUnion t.val h).orderIsoOfFin
      (by simp only [Finset.card_disjUnion, Set.powersetCard.card_eq])).symm
    (Equiv.Finset.disjUnionEquiv _ _ h
      (Sum.inr (t.val.orderIsoOfFin (Set.powersetCard.card_eq t) i)))).val = _
  rw [Equiv.Finset.disjUnionEquiv_inr, Finset.orderIsoOfFin_symm_apply]
  have hu : s.val.disjUnion t.val h = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp only [Finset.card_disjUnion, Set.powersetCard.card_eq, Fintype.card_fin]
  simp only [Finset.coe_orderIsoOfFin_apply]
  rw [hu, Fin.sort_univ, List.idxOf_finRange]

private def pairPermutation : Fin 6 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 1 3,
    Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2,
    Equiv.swap 0 2 * Equiv.swap 1 3]

private theorem permOfDisjoint_pair (p : Fin 6) :
    Set.powersetCard.permOfDisjoint (pair_disjoint p) = pairPermutation p := by
  apply Equiv.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [perm_castAdd, pairIndex_orderEmb]
    fin_cases p <;> fin_cases j <;> decide
  · rw [perm_natAdd, pairIndex_orderEmb]
    fin_cases p <;> fin_cases j <;> decide

private theorem pair_sign (p : Fin 6) :
    Set.powersetCard.sign (pairIndex p) = (![1, -1, 1, 1, -1, 1] : Fin 6 → ℤˣ) p := by
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign
    (by decide : 2 + 2 = Fintype.card (Fin 4)) _ _ (pair_disjoint p), permOfDisjoint_pair]
  fin_cases p <;> norm_num [pairPermutation, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The genuine exterior basis, indexed in the shared `01,02,03,12,13,23` order. -/
def bivectorBasis (e : OrthonormalBasis (Fin 4) ℝ V) :
    Module.Basis (Fin 6) ℝ (⋀[ℝ]^2 V) :=
  (e.toBasis.exteriorPower 2).reindex pairIndex.symm

/-- The index of the top exterior basis vector. -/
def topIndex (e : OrthonormalBasis (Fin 4) ℝ V) :
    Set.powersetCard (Fin 4) (Module.finrank ℝ V) :=
  ⟨Finset.univ, by rw [Module.finrank_eq_card_basis e.toBasis]; simp⟩

omit [FiniteDimensional ℝ V] in
private theorem topIndex_unique (e : OrthonormalBasis (Fin 4) ℝ V)
    (s : Set.powersetCard (Fin 4) (Module.finrank ℝ V)) : s = topIndex e := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card _ (by simp [Module.finrank_eq_card_basis e.toBasis])

/-- The normalized positive volume equivalence associated to the ordered frame. -/
def volume (e : OrthonormalBasis (Fin 4) ℝ V) :
    (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective ((e.toBasis.exteriorPower _).coord (topIndex e)) (by
    constructor
    · intro u v h
      apply (e.toBasis.exteriorPower _).ext_elem
      intro s
      rw [topIndex_unique e s]
      exact h
    · intro r
      refine ⟨r • e.toBasis.topVector, ?_⟩
      change (e.toBasis.exteriorPower _).coord (topIndex e)
        (r • (e.toBasis.exteriorPower _) (topIndex e)) = r
      simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one])

omit [FiniteDimensional ℝ V] in
@[simp] theorem volume_topVector (e : OrthonormalBasis (Fin 4) ℝ V) :
    volume e e.toBasis.topVector = 1 := by
  change (e.toBasis.exteriorPower _).coord (topIndex e)
    ((e.toBasis.exteriorPower _) (topIndex e)) = 1
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The metric bilinear form is a genuine perfect pairing. -/
theorem inner_bijective : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro u v h
    apply ext_inner_right ℝ
    intro w
    exact LinearMap.congr_fun h w
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp) ).mp hi⟩

/-- The bilinear form used by mathlib's Hodge star agrees with the canonical
exterior-power metric, not the inherited ordered tensor metric. -/
theorem exterior_inner (u v : ⋀[ℝ]^2 V) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) 2 u v = ⟪u, v⟫ := by
  have h : LinearMap.BilinForm.exteriorPower (innerₗ V) 2 = innerₗ (⋀[ℝ]^2 V) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro b
    simp [LinearMap.BilinForm.exteriorPower, exteriorPower.inner_ιMulti_ιMulti]
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

omit [FiniteDimensional ℝ V] in
/-- The two middle degrees add to the actual fiber dimension. -/
theorem degree_eq (e : OrthonormalBasis (Fin 4) ℝ V) :
    2 + 2 = Module.finrank ℝ V := by
  rw [Module.finrank_eq_card_basis e.toBasis]
  rfl

/-- The Hodge star supplied by mathlib, with the frame's normalized orientation. -/
def hodge (e : OrthonormalBasis (Fin 4) ℝ V) : (⋀[ℝ]^2 V) ≃ₗ[ℝ] ⋀[ℝ]^2 V :=
  exteriorPower.hodgeStar (innerₗ V) inner_bijective (volume e)
    (degree_eq e)

/-- Its defining equation with the genuine wedge pairing and exterior metric. -/
theorem inner_hodge (e : OrthonormalBasis (Fin 4) ℝ V) (u v : ⋀[ℝ]^2 V) :
    ⟪hodge e u, v⟫ = exteriorPower.wedgePairing (volume e)
      (degree_eq e) u v := by
  rw [← exterior_inner]
  change LinearMap.BilinForm.exteriorPower (innerₗ V) 2
    ((LinearEquiv.ofBijective (LinearMap.BilinForm.exteriorPower (innerₗ V) 2)
      (LinearMap.BilinForm.bijective_exteriorPower (innerₗ V) 2 inner_bijective)).symm
      (exteriorPower.wedgePairing (volume e)
        (degree_eq e) u)) v = _
  simp

/-- The shared increasing-pair exterior basis is orthonormal. -/
theorem bivectorBasis_inner (e : OrthonormalBasis (Fin 4) ℝ V) (p q : Fin 6) :
    ⟪bivectorBasis e p, bivectorBasis e q⟫ = if p = q then 1 else 0 := by
  simp only [bivectorBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp only [← OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.coe_toBasis]
  rw [(e.exteriorPower 2).inner_eq_ite]
  simp

omit [FiniteDimensional ℝ V] in
private theorem wedgePairing_basis (e : OrthonormalBasis (Fin 4) ℝ V) (p q : Fin 6) :
    exteriorPower.wedgePairing (volume e)
      (degree_eq e)
        (bivectorBasis e p) (bivectorBasis e q) =
      (Set.powersetCard.sign (pairIndex p)) •
        (if Disjoint (pairIndex p).val (pairIndex q).val then (1 : ℝ) else 0) := by
  rw [exteriorPower.wedgePairing_eq_apply_topVector_smul _ _ e.toBasis]
  simp only [volume_topVector, one_smul, bivectorBasis, Module.Basis.reindex_apply,
    Equiv.symm_symm, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Module.Basis.repr_self, Module.Basis.repr_symm_single_one, Module.Basis.groupSMul_apply]
  simp only [Pi.smul_apply', Module.Basis.reindex_apply, LinearMap.smul_apply,
    Module.Basis.dualBasis_apply_self]
  congr 1
  simp only [Set.powersetCard.disjoint_iff_eq_compl
    (by decide : 2 + 2 = Fintype.card (Fin 4)), Equiv.eq_symm_apply, eq_comm]

/-- The actual Hodge pairing has exactly the shared orientation signs. -/
theorem inner_hodge_basis (e : OrthonormalBasis (Fin 4) ℝ V) (p q : Fin 6) :
    ⟪hodge e (bivectorBasis e p), bivectorBasis e q⟫ =
      TwoFormRepresentation4.star p q := by
  rw [inner_hodge, wedgePairing_basis, pair_sign]
  fin_cases p <;> fin_cases q <;>
    norm_num [pairIndex, TwoFormRepresentation4.star, Finset.disjoint_left,
      Units.smul_def]

/-- Coordinates in this genuine orthonormal exterior basis are metric pairings. -/
theorem repr_eq_inner (e : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) (p : Fin 6) :
    (bivectorBasis e).repr u p = ⟪bivectorBasis e p, u⟫ := by
  classical
  calc
    _ = ∑ q, (bivectorBasis e).repr u q * ⟪bivectorBasis e p, bivectorBasis e q⟫ := by
      simp [bivectorBasis_inner]
    _ = ⟪bivectorBasis e p, ∑ q, (bivectorBasis e).repr u q • bivectorBasis e q⟫ := by
      simp only [inner_sum, real_inner_smul_right]
    _ = _ := by rw [(bivectorBasis e).sum_repr]

/-- The six by six star used in the signature proof is the matrix of mathlib's
actual Hodge star, in the genuine oriented orthonormal exterior basis. -/
theorem matrix_hodge (e : OrthonormalBasis (Fin 4) ℝ V) :
    LinearMap.toMatrix (bivectorBasis e) (bivectorBasis e) (hodge e).toLinearMap =
      TwoFormRepresentation4.star := by
  ext p q
  rw [LinearMap.toMatrix_apply, repr_eq_inner, real_inner_comm]
  change ⟪hodge e (bivectorBasis e q), bivectorBasis e p⟫ = TwoFormRepresentation4.star p q
  rw [inner_hodge_basis]
  fin_cases p <;> fin_cases q <;> rfl

/-- Coordinate action of the genuine Hodge star. -/
theorem repr_hodge (e : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    (fun p => (bivectorBasis e).repr (hodge e u) p) =
      TwoFormRepresentation4.star.mulVec (fun p => (bivectorBasis e).repr u p) := by
  simpa only [matrix_hodge, LinearEquiv.coe_coe] using
    (LinearMap.toMatrix_mulVec_repr (bivectorBasis e) (bivectorBasis e)
      (hodge e).toLinearMap u).symm

/-- The actual middle-dimensional Hodge star is an involution. -/
theorem hodge_sq (e : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    hodge e (hodge e u) = u := by
  apply (bivectorBasis e).ext_elem
  intro p
  have h := congrFun (repr_hodge e (hodge e u)) p
  rw [repr_hodge, Matrix.mulVec_mulVec, star_squared, Matrix.one_mulVec] at h
  exact h

/-- The coordinate dot product is the canonical exterior-power inner product. -/
theorem inner_eq_dotProduct (e : OrthonormalBasis (Fin 4) ℝ V)
    (u v : ⋀[ℝ]^2 V) :
    ⟪u, v⟫ = dotProduct (fun p => (bivectorBasis e).repr u p)
      (fun p => (bivectorBasis e).repr v p) := by
  calc
    _ = ⟪∑ p, (bivectorBasis e).repr u p • bivectorBasis e p, v⟫ := by
      rw [(bivectorBasis e).sum_repr]
    _ = _ := by simp only [sum_inner, real_inner_smul_left, ← repr_eq_inner, dotProduct]

/-- Hodge star preserves the genuine exterior-power metric. -/
theorem inner_hodge_hodge (e : OrthonormalBasis (Fin 4) ℝ V)
    (u v : ⋀[ℝ]^2 V) : ⟪hodge e u, hodge e v⟫ = ⟪u, v⟫ := by
  rw [inner_eq_dotProduct e, inner_eq_dotProduct e u v, repr_hodge, repr_hodge]
  simp [dotProduct, Matrix.mulVec, TwoFormRepresentation4.star, Fin.sum_univ_succ]
  ring

/-- Hodge star as an isometric linear equivalence for the exterior metric. -/
def hodgeIsometry (e : OrthonormalBasis (Fin 4) ℝ V) :
    (⋀[ℝ]^2 V) ≃ₗᵢ[ℝ] (⋀[ℝ]^2 V) where
  toLinearEquiv := hodge e
  norm_map' := ((hodge e).toLinearMap.isometryOfInner (inner_hodge_hodge e)).norm_map

@[simp] theorem hodge_norm (e : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    ‖hodge e u‖ = ‖u‖ := (hodgeIsometry e).norm_map u

omit [FiniteDimensional ℝ V] in
/-- Our pair-indexed basis consists of the actual increasing simple bivectors. -/
theorem bivectorBasis_apply (e : OrthonormalBasis (Fin 4) ℝ V) (p : Fin 6) :
    bivectorBasis e p = exteriorPower.ιMulti ℝ 2 ![e (pairFirst p), e (pairSecond p)] := by
  simp only [bivectorBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [pairIndex_eq, Equiv.symm_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Musical duality identifies the genuine exterior-basis coordinates with
our already shared actual alternating-form coordinates. -/
theorem coordinates_musical (e : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    TwoFormWedge4.coordinates (exteriorPower.musicalEquiv 2 u) e =
      fun p => (bivectorBasis e).repr u p := by
  funext p
  rw [repr_eq_inner, real_inner_comm, bivectorBasis_apply]
  exact exteriorPower.musicalEquiv_apply 2 u _

/-- The actual Hodge star transported through PC/GC musical duality acts by
our finite star on actual alternating-form coordinates. -/
theorem coordinates_musical_hodge (e : OrthonormalBasis (Fin 4) ℝ V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    TwoFormWedge4.coordinates
      (exteriorPower.musicalEquiv 2 (hodge e ((exteriorPower.musicalEquiv 2).symm α))) e =
      TwoFormRepresentation4.star.mulVec (TwoFormWedge4.coordinates α e) := by
  rw [coordinates_musical, repr_hodge, ← coordinates_musical]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

private def chiralVector (ε : ℝ) (a : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![a 0, a 1, a 2, ε * a 2, -ε * a 1, ε * a 0]

private theorem star_chiralVector (ε : ℝ) (hε : ε ^ 2 = 1) (a : Fin 3 → ℝ) :
    TwoFormRepresentation4.star.mulVec (chiralVector ε a) = ε • chiralVector ε a := by
  have hε' : ε * ε = 1 := by nlinarith
  ext p
  fin_cases p <;>
    simp [Matrix.mulVec, dotProduct, TwoFormRepresentation4.star, chiralVector,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hε']

private theorem equivFun_hodge (e : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    (bivectorBasis e).equivFun (hodge e u) =
      TwoFormRepresentation4.star.mulVec ((bivectorBasis e).equivFun u) :=
  repr_hodge e u

private def chiralMap (e : OrthonormalBasis (Fin 4) ℝ V) (ε : ℝ) (hε : ε ^ 2 = 1) :
    (Fin 3 → ℝ) →ₗ[ℝ] Module.End.eigenspace (hodge e).toLinearMap ε where
  toFun a := ⟨(bivectorBasis e).equivFun.symm (chiralVector ε a), by
    rw [Module.End.mem_eigenspace_iff]
    apply (bivectorBasis e).equivFun.injective
    change (bivectorBasis e).equivFun (hodge e _) = _
    rw [equivFun_hodge, map_smul, LinearEquiv.apply_symm_apply]
    exact star_chiralVector ε hε a⟩
  map_add' a b := by
    apply Subtype.ext
    change (bivectorBasis e).equivFun.symm _ =
      (bivectorBasis e).equivFun.symm _ + (bivectorBasis e).equivFun.symm _
    rw [← map_add]
    congr 1
    ext p
    fin_cases p <;> simp [chiralVector, mul_add]
  map_smul' r a := by
    apply Subtype.ext
    change (bivectorBasis e).equivFun.symm _ = r • (bivectorBasis e).equivFun.symm _
    rw [← map_smul]
    congr 1
    ext p
    fin_cases p <;> simp [chiralVector, mul_left_comm]

/-- The true Hodge eigenspace of either sign has three independent real
coordinates. The map uses unnormalized combinations of complementary simple
bivectors; its target carries the genuine exterior metric. -/
def chiralEquiv (e : OrthonormalBasis (Fin 4) ℝ V) (ε : ℝ) (hε : ε ^ 2 = 1) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] Module.End.eigenspace (hodge e).toLinearMap ε :=
  LinearEquiv.ofBijective (chiralMap e ε hε) ⟨by
    intro a b hab
    have h := congrArg (fun z => (bivectorBasis e).equivFun z.val) hab
    change (bivectorBasis e).equivFun ((bivectorBasis e).equivFun.symm _) =
      (bivectorBasis e).equivFun ((bivectorBasis e).equivFun.symm _) at h
    simp only [LinearEquiv.apply_symm_apply] at h
    ext p
    fin_cases p
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2,
    by
    intro u
    let c := (bivectorBasis e).equivFun u.val
    refine ⟨![c 0, c 1, c 2], ?_⟩
    apply Subtype.ext
    apply (bivectorBasis e).equivFun.injective
    change (bivectorBasis e).equivFun ((bivectorBasis e).equivFun.symm _) = c
    rw [LinearEquiv.apply_symm_apply]
    have hu := Module.End.mem_eigenspace_iff.mp u.property
    have h := congrArg (bivectorBasis e).equivFun hu
    change (bivectorBasis e).equivFun (hodge e u.val) = _ at h
    rw [equivFun_hodge, map_smul] at h
    change TwoFormRepresentation4.star.mulVec c = ε • c at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Matrix.mulVec, dotProduct, TwoFormRepresentation4.star,
      Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    ext p
    fin_cases p <;> simp [chiralVector] <;> linarith⟩

/-- The actual self-dual two-vector space has dimension three. -/
theorem finrank_selfDual (e : OrthonormalBasis (Fin 4) ℝ V) :
    Module.finrank ℝ (Module.End.eigenspace (hodge e).toLinearMap 1) = 3 := by
  rw [← (chiralEquiv e 1 (by norm_num)).finrank_eq]
  simp

/-- The actual anti-self-dual two-vector space has dimension three. -/
theorem finrank_antiSelfDual (e : OrthonormalBasis (Fin 4) ℝ V) :
    Module.finrank ℝ (Module.End.eigenspace (hodge e).toLinearMap (-1)) = 3 := by
  rw [← (chiralEquiv e (-1) (by norm_num)).finrank_eq]
  simp

/-- The actual star is symmetric for the exterior-power inner product. -/
theorem hodge_isSymmetric (e : OrthonormalBasis (Fin 4) ℝ V) :
    (hodge e).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪hodge e u, v⟫ = ⟪u, hodge e v⟫
  simpa only [hodge_sq] using (inner_hodge_hodge e u (hodge e v))

/-- The two genuine chiral subspaces are orthogonal. -/
theorem inner_selfDual_antiSelfDual (e : OrthonormalBasis (Fin 4) ℝ V)
    (u : Module.End.eigenspace (hodge e).toLinearMap 1)
    (v : Module.End.eigenspace (hodge e).toLinearMap (-1)) :
    ⟪u.val, v.val⟫ = 0 := by
  have hu := Module.End.mem_eigenspace_iff.mp u.property
  have hv := Module.End.mem_eigenspace_iff.mp v.property
  have h := hodge_isSymmetric e u.val v.val
  rw [hu, hv] at h
  simp only [one_smul, neg_one_smul, inner_neg_right] at h
  linarith

end Inner
end IndexTheory.Index.HodgeStar4
