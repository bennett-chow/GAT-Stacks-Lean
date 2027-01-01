import Continuation.SignatureTwoFormCoordinates.TwoFormCoordinates
import Continuation.SignatureHodgeAlgebra.ExteriorVolume
import Continuation.SignatureHodgeAlgebra.MusicalEquivalence
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases

/-! The actual Hodge star in the original six two-form coordinates and canonical exterior metric. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace
open ContinuousAlternatingMap
namespace IndexTheory
open CurvatureCoordinates4

/-- Hodge star in the ordered positive orthonormal wedge basis
`01, 02, 03, 12, 13, 23`. -/
private def twoFormStarCoordinates : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun a := ![a 5, -a 4, a 3, a 2, -a 1, a 0]
  invFun a := ![a 5, -a 4, a 3, a 2, -a 1, a 0]
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv a := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c a := by ext i; fin_cases i <;> simp

@[simp] private theorem twoFormStarCoordinates_apply_twice (a : Fin 6 → ℝ) :
    twoFormStarCoordinates (twoFormStarCoordinates a) = a :=
  twoFormStarCoordinates.left_inv a

private theorem twoFormStarCoordinates_dotProduct (a b : Fin 6 → ℝ) :
    ∑ i, twoFormStarCoordinates a i * twoFormStarCoordinates b i = ∑ i, a i * b i := by
  simp [twoFormStarCoordinates, Fin.sum_univ_succ]
  ring

private theorem wedgeTop_twoFormStarCoordinates (a b : Fin 6 → ℝ) :
    wedgeTop a (twoFormStarCoordinates b) = ∑ i, a i * b i := by
  simp [wedgeTop, twoFormStarCoordinates, Fin.sum_univ_succ]
  ring

private theorem trace_twoFormStarCoordinates :
    LinearMap.trace ℝ (Fin 6 → ℝ) twoFormStarCoordinates.toLinearMap = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 6))]
  simp [Matrix.trace, Matrix.diag, twoFormStarCoordinates, Fin.sum_univ_succ]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Hodge star on actual two-forms for the metric and orientation represented by `b`.
Its metric characterization below uses the canonical exterior-power inner product. -/
private def twoFormStar (b : Module.Basis (Fin 4) ℝ V) :
    (V [⋀^Fin 2]→L[ℝ] ℝ) ≃ₗ[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  (twoFormCoordinatesEquiv b).trans (twoFormStarCoordinates.trans (twoFormCoordinatesEquiv b).symm)

@[simp] private theorem twoFormCoordinates_star
    (b : Module.Basis (Fin 4) ℝ V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates (twoFormStar b α) b = twoFormStarCoordinates (twoFormCoordinates α b) :=
  twoFormCoordinates_ofCoordinates b _

@[simp] private theorem twoFormStar_apply_twice
    (b : Module.Basis (Fin 4) ℝ V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormStar b (twoFormStar b α) = α := by
  apply (twoFormCoordinatesEquiv b).injective
  change twoFormCoordinates (twoFormStar b (twoFormStar b α)) b = twoFormCoordinates α b
  rw [twoFormCoordinates_star,twoFormCoordinates_star,twoFormStarCoordinates_apply_twice]

private theorem trace_twoFormStar (b : Module.Basis (Fin 4) ℝ V) :
    LinearMap.trace ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) (twoFormStar b).toLinearMap = 0 := by
  have he : (twoFormStar b).toLinearMap =
      (twoFormCoordinatesEquiv b).symm.conj twoFormStarCoordinates.toLinearMap := rfl
  rw [he,LinearMap.trace_conj',trace_twoFormStarCoordinates]


end IndexTheory
namespace IndexTheory
open CurvatureCoordinates4
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem sum_fin_two_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 2 -> Idx) -> α) :
    (∑ I0 : Fin 2 -> Idx, F I0) =
      ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
    (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
  · rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [finTwoArrowEquiv]


/-- The six increasing pair coordinates carry the canonical exterior inner
product, without the factor `2!` present in the full alternating tensor norm. -/
theorem twoFormCoordinates_inner
    (b : OrthonormalBasis (Fin 4) ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ p : Fin 6, twoFormCoordinates α b p * twoFormCoordinates β b p =
      ⟪(exteriorPower.musicalEquiv 2).symm α,(exteriorPower.musicalEquiv 2).symm β⟫ := by
  have he (γ : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → Fin 4) :
      γ (fun i => b (v i)) = twoFormValue (twoFormCoordinates γ b) (v 0) (v 1) := by
    rw [twoFormValue_twoFormCoordinates]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h := exteriorPower.sum_mul_eq_factorial_mul_inner 2 b α β
  simp_rw [he] at h
  rw [sum_fin_two_fun] at h
  simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
  have hs (a c : Fin 6 → ℝ) :
      (∑ i : Fin 4, ∑ j : Fin 4, twoFormValue a i j * twoFormValue c i j) =
        2 * ∑ p : Fin 6, a p * c p := by
    simp [Fin.sum_univ_succ, twoFormValue]
    ring
  rw [hs] at h
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,mul_one] at h
  linarith

/-- Defining Hodge pairing on actual alternating forms and the actual canonical
exterior-power metric, in the orientation specified by the orthonormal frame. -/
private theorem wedge_twoFormStar_eq_exterior_inner
    (b : OrthonormalBasis (Fin 4) ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeProduct α (twoFormStar b.toBasis β) (ContinuousLinearMap.mul ℝ ℝ) b =
      ⟪(exteriorPower.musicalEquiv 2).symm α,(exteriorPower.musicalEquiv 2).symm β⟫ := by
  rw [← wedgeTop_twoFormCoordinates]
  change wedgeTop (twoFormCoordinates α b.toBasis)
    (twoFormCoordinates (twoFormStar b.toBasis β) b.toBasis) = _
  rw [twoFormCoordinates_star,wedgeTop_twoFormStarCoordinates]
  exact twoFormCoordinates_inner b α β

/-- Hodge star preserves the canonical exterior metric, not the unrelated
operator norm on continuous alternating maps. -/
private theorem twoFormStar_preserves_exterior_inner
    (b : OrthonormalBasis (Fin 4) ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ⟪(exteriorPower.musicalEquiv 2).symm (twoFormStar b.toBasis α),
      (exteriorPower.musicalEquiv 2).symm (twoFormStar b.toBasis β)⟫ =
      ⟪(exteriorPower.musicalEquiv 2).symm α,(exteriorPower.musicalEquiv 2).symm β⟫ := by
  rw [← twoFormCoordinates_inner b, ← twoFormCoordinates_inner b]
  change (∑ p : Fin 6, twoFormCoordinates (twoFormStar b.toBasis α) b.toBasis p *
    twoFormCoordinates (twoFormStar b.toBasis β) b.toBasis p) = _
  rw [twoFormCoordinates_star,twoFormCoordinates_star,twoFormStarCoordinates_dotProduct]
  rfl

/-- The same Hodge involution on canonical exterior powers, obtained through
its established musical equivalence with actual alternating two-forms. -/
private def exteriorTwoFormStar (b : OrthonormalBasis (Fin 4) ℝ V) :
    (⋀[ℝ]^2 V) ≃ₗᵢ[ℝ] (⋀[ℝ]^2 V) :=
  let f := ((exteriorPower.musicalEquiv 2).toLinearEquiv.trans (twoFormStar b.toBasis)).trans
    (exteriorPower.musicalEquiv 2).symm.toLinearEquiv
  f.isometryOfInner fun u v => by
    simpa only [f, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.symm_apply_apply] using
      twoFormStar_preserves_exterior_inner b (exteriorPower.musicalEquiv 2 u)
        (exteriorPower.musicalEquiv 2 v)

private theorem musical_exteriorTwoFormStar
    (b : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    exteriorPower.musicalEquiv 2 (exteriorTwoFormStar b u) =
      twoFormStar b.toBasis (exteriorPower.musicalEquiv 2 u) := by
  simp [exteriorTwoFormStar]

@[simp] private theorem exteriorTwoFormStar_apply_twice
    (b : OrthonormalBasis (Fin 4) ℝ V) (u : ⋀[ℝ]^2 V) :
    exteriorTwoFormStar b (exteriorTwoFormStar b u) = u := by
  simp [exteriorTwoFormStar, twoFormStar_apply_twice]

private theorem exteriorTwoFormStar_inner
    (b : OrthonormalBasis (Fin 4) ℝ V) (u v : ⋀[ℝ]^2 V) :
    ⟪exteriorTwoFormStar b u,exteriorTwoFormStar b v⟫ = ⟪u,v⟫ :=
  (exteriorTwoFormStar b).inner_map_map u v

private theorem trace_exteriorTwoFormStar (b : OrthonormalBasis (Fin 4) ℝ V) :
    LinearMap.trace ℝ (⋀[ℝ]^2 V) (exteriorTwoFormStar b).toLinearMap = 0 := by
  have he : (exteriorTwoFormStar b).toLinearMap =
      (exteriorPower.musicalEquiv 2).symm.toLinearEquiv.conj
        (twoFormStar b.toBasis).toLinearMap := rfl
  rw [he,LinearMap.trace_conj',trace_twoFormStar]

end IndexTheory
end

noncomputable section
open scoped BigOperators RealInnerProductSpace
open ContinuousAlternatingMap
namespace IndexTheory
open CurvatureCoordinates4
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem innerBilin_bijective : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f z) h
  exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left

private theorem exterior_innerBilin (k : ℕ) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) k = innerₗ (⋀[ℝ]^k V) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro u
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change LinearMap.BilinForm.exteriorPower (innerₗ V) k
    (exteriorPower.ιMulti ℝ k u) (exteriorPower.ιMulti ℝ k v) =
    ⟪exteriorPower.ιMulti ℝ k u,exteriorPower.ιMulti ℝ k v⟫
  rw [exteriorPower.inner_ιMulti_ιMulti]
  simp [LinearMap.BilinForm.exteriorPower]

private theorem hodgeStar_inner_characterization
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (h22 : 2 + 2 = Module.finrank ℝ V) (u v : ⋀[ℝ]^2 V) :
    ⟪exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol h22 u,v⟫ =
      exteriorPower.wedgePairing vol h22 u v := by
  rw [← innerₗ_apply_apply, ← exterior_innerBilin]
  simp [exteriorPower.hodgeStar]

private def pairIndices (p : Fin 6) : Set.powersetCard (Fin 4) 2 :=
  ⟨{pairLeft p, pairRight p}, by
    change ({pairLeft p,pairRight p} : Finset (Fin 4)).card = 2
    fin_cases p <;> decide⟩

private theorem pairIndices_bijective : Function.Bijective pairIndices := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨by decide, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Set.powersetCard.card]
  norm_num [Nat.choose]

private theorem pairIndices_order (p : Fin 6) :
    (fun i => Set.powersetCard.ofFinEmbEquiv.symm (pairIndices p) i) =
      ![pairLeft p,pairRight p] := by
  symm
  apply Finset.orderEmbOfFin_unique (pairIndices p).prop
  · intro i
    fin_cases i <;> simp [pairIndices]
  · intro i j hij
    have hi : i = (0 : Fin 2) := by omega
    have hj : j = (1 : Fin 2) := by omega
    subst i j
    change pairLeft p < pairRight p
    fin_cases p <;> decide

private theorem pairIndices_perm_value (p : Fin 6)
    (hd : Disjoint (pairIndices p).val (pairIndices (5 - p)).val) (i : Fin 4) :
    Set.powersetCard.permOfDisjoint hd i =
      ![pairLeft p,pairRight p,pairLeft (5 - p),pairRight (5 - p)] i := by
  let U := Set.powersetCard.disjUnion hd
  have hu : U.val = Finset.univ := by
    change (pairIndices p).val.disjUnion (pairIndices (5 - p)).val hd = Finset.univ
    rw [Finset.disjUnion_eq_union]
    fin_cases p <;> decide
  have he : (fun j => ((Set.powersetCard.orderIsoOfFin U) j).val) = id := by
    symm
    apply Finset.orderEmbOfFin_unique U.prop
    · intro j
      simp [hu]
    · exact strictMono_id
  have hinv (x : U.val) : (Set.powersetCard.orderIsoOfFin U).symm x = x.val := by
    calc
      _ = ((Set.powersetCard.orderIsoOfFin U)
        ((Set.powersetCard.orderIsoOfFin U).symm x)).val := (congrFun he _).symm
      _ = x.val := by rw [OrderIso.apply_symm_apply]
  let x : U.val := (Equiv.Finset.disjUnionEquiv _ _ hd)
    (((Set.powersetCard.orderIsoOfFin (pairIndices p)).toEquiv.sumCongr
      (Set.powersetCard.orderIsoOfFin (pairIndices (5 - p))).toEquiv)
        (finSumFinEquiv.symm i))
  change (Set.powersetCard.orderIsoOfFin U).symm x = _
  rw [hinv]
  dsimp only [x]
  fin_cases i <;>
    change Set.powersetCard.ofFinEmbEquiv.symm (pairIndices _) _ = _
  all_goals rw [show (Set.powersetCard.ofFinEmbEquiv.symm (pairIndices _) : Fin 2 → Fin 4) =
    ![pairLeft _,pairRight _] from pairIndices_order _]
  all_goals rfl

private theorem pairIndices_sign (p : Fin 6) :
    Set.powersetCard.sign (pairIndices p) = ![1,-1,1,1,-1,1] p := by
  have hd : Disjoint (pairIndices p).val (pairIndices (5 - p)).val := by
    fin_cases p <;> decide
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign (by decide) _ _ hd,
    Equiv.Perm.sign_eq_prod_prod_Iio]
  simp_rw [pairIndices_perm_value]
  fin_cases p <;> decide

omit [FiniteDimensional ℝ V] in
private theorem wedgePairing_basis
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (h22 : 2 + 2 = Module.finrank ℝ V)
    (I J : Set.powersetCard (Fin 4) 2) :
    exteriorPower.wedgePairing vol h22 (b.toBasis.exteriorPower 2 I)
      (b.toBasis.exteriorPower 2 J) =
      Set.powersetCard.sign I • (if Disjoint I.val J.val then (1 : ℝ) else 0) := by
  classical
  rw [exteriorPower.wedgePairing_eq_apply_topVector_smul vol h22 b.toBasis]
  simp [hvol, -Module.Basis.coe_dualBasis, -exteriorPower.coe_basis,
    Module.Basis.groupSMul_apply, Module.Basis.dualBasis_apply_self,
    Equiv.eq_symm_apply, eq_comm (b := I),
    Set.powersetCard.disjoint_iff_eq_compl (show 2+2=Fintype.card (Fin 4) by decide)]

private theorem coordinates_musical_basis
    (b : OrthonormalBasis (Fin 4) ℝ V) (p : Fin 6) :
    twoFormCoordinates (exteriorPower.musicalEquiv 2
      (b.toBasis.exteriorPower 2 (pairIndices p))) b = Pi.single p 1 := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hf : (b.toBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm (pairIndices p)) =
      ![b (pairLeft p),b (pairRight p)] := by
    rw [show (Set.powersetCard.ofFinEmbEquiv.symm (pairIndices p) : Fin 2 → Fin 4) =
      ![pairLeft p,pairRight p] from pairIndices_order p]
    funext i
    fin_cases i <;> rfl
  rw [hf]
  funext q
  change exteriorPower.musicalEquiv 2 (exteriorPower.ιMulti ℝ 2 _)
    ![b (pairLeft q),b (pairRight q)] = _
  rw [exteriorPower.musicalEquiv_ιMulti_apply, Matrix.det_fin_two]
  fin_cases p <;> fin_cases q <;>
    simp [pairLeft,pairRight,b.inner_eq_ite]

private theorem wedgePairing_eq_inner_star
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (h22 : 2 + 2 = Module.finrank ℝ V) :
    exteriorPower.wedgePairing vol h22 =
      (innerₗ (⋀[ℝ]^2 V)).comp (exteriorTwoFormStar b).toLinearMap := by
  apply (b.toBasis.exteriorPower 2).ext
  intro I
  obtain ⟨p,rfl⟩ := pairIndices_bijective.surjective I
  apply (b.toBasis.exteriorPower 2).ext
  intro J
  obtain ⟨q,rfl⟩ := pairIndices_bijective.surjective J
  change exteriorPower.wedgePairing vol h22 (b.toBasis.exteriorPower 2 (pairIndices p))
    (b.toBasis.exteriorPower 2 (pairIndices q)) =
    ⟪(exteriorPower.musicalEquiv 2).symm
      (twoFormStar b.toBasis (exteriorPower.musicalEquiv 2
        (b.toBasis.exteriorPower 2 (pairIndices p)))),b.toBasis.exteriorPower 2 (pairIndices q)⟫
  rw [wedgePairing_basis b vol hvol h22]
  have hmetric := twoFormCoordinates_inner b
    (twoFormStar b.toBasis (exteriorPower.musicalEquiv 2
      (b.toBasis.exteriorPower 2 (pairIndices p))))
    (exteriorPower.musicalEquiv 2 (b.toBasis.exteriorPower 2 (pairIndices q)))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hmetric
  rw [← hmetric]
  have hs := twoFormCoordinates_star b.toBasis (exteriorPower.musicalEquiv 2
    (b.toBasis.exteriorPower 2 (pairIndices p)))
  change twoFormCoordinates (twoFormStar b.toBasis (exteriorPower.musicalEquiv 2
    (b.toBasis.exteriorPower 2 (pairIndices p)))) b =
    twoFormStarCoordinates (twoFormCoordinates (exteriorPower.musicalEquiv 2
      (b.toBasis.exteriorPower 2 (pairIndices p))) b) at hs
  rw [hs,coordinates_musical_basis b p,coordinates_musical_basis b q,pairIndices_sign]
  fin_cases p <;> fin_cases q <;>
    simp [twoFormStarCoordinates,Pi.single_apply,
      pairIndices,pairLeft,pairRight,Finset.disjoint_left]

/-- The six-coordinate operator is Mathlib's Hodge star for the unit volume
in the same oriented orthonormal basis. -/
private theorem exteriorTwoFormStar_eq_hodgeStar
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    (exteriorTwoFormStar b).toLinearEquiv =
      exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
        (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm) := by
  apply LinearEquiv.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [hodgeStar_inner_characterization,wedgePairing_eq_inner_star b vol hvol]
  rfl

theorem hodgeStar_apply_twice_of_volume_basis
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (u : ⋀[ℝ]^2 V) :
    exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
      (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm)
      (exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
        (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm) u) = u := by
  rw [← exteriorTwoFormStar_eq_hodgeStar b vol hvol]
  exact exteriorTwoFormStar_apply_twice b u

theorem hodgeStar_isometry_of_volume_basis
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    Isometry (exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
      (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm)) := by
  rw [← exteriorTwoFormStar_eq_hodgeStar b vol hvol]
  exact (exteriorTwoFormStar b).isometry

theorem hodgeStar_trace_eq_zero_of_volume_basis
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) :
    LinearMap.trace ℝ (⋀[ℝ]^2 V)
      (exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
        (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm)).toLinearMap = 0 := by
  rw [← exteriorTwoFormStar_eq_hodgeStar b vol hvol]
  exact trace_exteriorTwoFormStar b


/-- The actual Mathlib Hodge star has the complementary-pair matrix in the
ordered orthonormal two-form coordinates. -/
theorem hodgeStar_twoFormCoordinates
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (u : ⋀[ℝ]^2 V) :
    twoFormCoordinates (exteriorPower.musicalEquiv 2
      (exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
        (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm) u)) b =
      let a := twoFormCoordinates (exteriorPower.musicalEquiv 2 u) b
      ![a 5,-a 4,a 3,a 2,-a 1,a 0] := by
  rw [← exteriorTwoFormStar_eq_hodgeStar b vol hvol]
  rw [show (exteriorTwoFormStar b).toLinearEquiv u = exteriorTwoFormStar b u from rfl,
    musical_exteriorTwoFormStar]
  exact twoFormCoordinates_star b.toBasis _

/-- The defining wedge identity for Mathlib's Hodge star uses the canonical
exterior-power inner product with no alternating-tensor factorial. -/
theorem wedge_musical_hodgeStar_eq_inner
    (b : OrthonormalBasis (Fin 4) ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : vol b.toBasis.topVector = 1) (u v : ⋀[ℝ]^2 V) :
    wedgeProduct (exteriorPower.musicalEquiv 2 u)
      (exteriorPower.musicalEquiv 2
        (exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) innerBilin_bijective vol
          (by simpa using (Module.finrank_eq_card_basis b.toBasis).symm) v))
      (ContinuousLinearMap.mul ℝ ℝ) b = ⟪u,v⟫ := by
  rw [← exteriorTwoFormStar_eq_hodgeStar b vol hvol]
  rw [show (exteriorTwoFormStar b).toLinearEquiv v = exteriorTwoFormStar b v from rfl,
    musical_exteriorTwoFormStar]
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    wedge_twoFormStar_eq_exterior_inner b (exteriorPower.musicalEquiv 2 u)
      (exteriorPower.musicalEquiv 2 v)

end IndexTheory
