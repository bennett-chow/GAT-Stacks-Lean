import Continuation.SignatureHodgeAlgebra.All
import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar

/-! Original Hodge identities on the actual exterior powers and smooth forms. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace exteriorPower
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem shared_innerBilin_bijective : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f z) h
  exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left

private theorem shared_exterior_innerBilin (k : ℕ) :
    LinearMap.BilinForm.exteriorPower (innerₗ V) k = innerₗ (⋀[ℝ]^k V) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro u
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change LinearMap.BilinForm.exteriorPower (innerₗ V) k
    (exteriorPower.ιMulti ℝ k u) (exteriorPower.ιMulti ℝ k v) =
    ⟪exteriorPower.ιMulti ℝ k u, exteriorPower.ιMulti ℝ k v⟫
  rw [exteriorPower.inner_ιMulti_ιMulti]
  simp [LinearMap.BilinForm.exteriorPower]

/-- The defining inner-product identity for the canonical input-first Hodge star. -/
theorem hodgeStar_inner {k l : ℕ}
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hkl : k + l = Module.finrank ℝ V) (u : ⋀[ℝ]^k V) (v : ⋀[ℝ]^l V) :
    ⟪exteriorPower.hodgeStar (innerₗ V) shared_innerBilin_bijective vol hkl u, v⟫ =
      exteriorPower.wedgePairing vol hkl u v := by
  rw [← innerₗ_apply_apply, ← shared_exterior_innerBilin]
  simp [exteriorPower.hodgeStar]

private theorem shared_hodgeStar_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k l : ℕ} (b : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hkl : k + l = Module.finrank ℝ V)
    (I : Set.powersetCard ι k) :
    exteriorPower.hodgeStar (innerₗ V) shared_innerBilin_bijective vol hkl
      (b.exteriorPower k I) =
      (vol b.toBasis.topVector * (Set.powersetCard.sign I : ℝ)) • b.exteriorPower l
        ((Set.powersetCard.compl (hkl.trans (Module.finrank_eq_card_basis b.toBasis))).symm I) := by
  classical
  apply shared_innerBilin_bijective.injective
  apply (b.exteriorPower l).toBasis.ext
  intro J
  change ⟪_, b.exteriorPower l J⟫ = ⟪_, b.exteriorPower l J⟫
  rw [hodgeStar_inner, real_inner_smul_left, OrthonormalBasis.inner_eq_ite]
  have hb (s : ℕ) (K : Set.powersetCard ι s) :
      b.exteriorPower s K = b.toBasis.exteriorPower s K := by
    rw [← OrthonormalBasis.toBasis_exteriorPower]
    rfl
  rw [hb k I, hb l J, exteriorPower.wedgePairing_eq_apply_topVector_smul vol hkl b.toBasis]
  simp [mul_comm, -Module.Basis.coe_dualBasis, -exteriorPower.coe_basis,
    Module.Basis.groupSMul_apply, Module.Basis.dualBasis_apply_self,
    Units.smul_def, zsmul_eq_mul,
    ← Set.powersetCard.disjoint_iff_eq_compl,
    Equiv.eq_symm_apply, Equiv.symm_apply_eq, eq_comm (b := I)]


/-- The operator norm of a top-exterior functional is its absolute value on the
unit top vector of any orthonormal basis. -/
theorem norm_volume_eq_norm_apply_topVector {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) →ₗ[ℝ] ℝ) :
    ‖vol.toContinuousLinearMap‖ = ‖vol b.toBasis.topVector‖ := by
  classical
  let J : Set.powersetCard ι (Module.finrank ℝ V) :=
    ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b.toBasis]⟩
  let : Unique (Set.powersetCard ι (Module.finrank ℝ V)) :=
    { default := J
      uniq s := Subtype.ext <| Finset.eq_univ_of_card _ <| by
        simp [Module.finrank_eq_card_basis b.toBasis] }
  let e := b.exteriorPower (Module.finrank ℝ V)
  have he : e J = b.toBasis.topVector := by
    change (b.exteriorPower (Module.finrank ℝ V)).toBasis J = _
    rw [OrthonormalBasis.toBasis_exteriorPower]
    exact b.toBasis.topVector_eq_exteriorPower J
  have hn : ‖b.toBasis.topVector‖ = 1 := by
    rw [← he]
    exact e.norm_eq_one J
  have hu (u : ⋀[ℝ]^(Module.finrank ℝ V) V) :
      u = (e.repr u J) • b.toBasis.topVector := by
    simpa only [Fintype.sum_unique,
      show (default : Set.powersetCard ι (Module.finrank ℝ V)) = J from rfl, he]
      using (e.sum_repr u).symm
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    rw [hu u, map_smul, norm_smul, norm_smul, hn, mul_one]
    exact le_of_eq (mul_comm _ _)
  · have h := (vol.toContinuousLinearMap).le_opNorm b.toBasis.topVector
    change ‖vol b.toBasis.topVector‖ ≤ ‖vol.toContinuousLinearMap‖ * ‖b.toBasis.topVector‖ at h
    simpa only [hn, mul_one] using h

/-- Hodge star scales the exterior inner product by the square of the volume
functional's operator norm. Unit exterior volume gives an isometry. -/
theorem hodgeStar_inner_map {k l : ℕ}
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hkl : k + l = Module.finrank ℝ V) (u v : ⋀[ℝ]^k V) :
    ⟪exteriorPower.hodgeStar (innerₗ V) shared_innerBilin_bijective vol hkl u,
      exteriorPower.hodgeStar (innerₗ V) shared_innerBilin_bijective vol hkl v⟫ =
        ‖vol.toLinearMap.toContinuousLinearMap‖ ^ 2 * ⟪u, v⟫ := by
  classical
  let b := stdOrthonormalBasis ℝ V
  let S := exteriorPower.hodgeStar (innerₗ V) shared_innerBilin_bijective vol hkl
  let f : (⋀[ℝ]^k V) →ₗ[ℝ] (⋀[ℝ]^l V) := S.toLinearMap
  have he : (innerₗ (⋀[ℝ]^l V)).compl₁₂ f f =
      ‖vol.toLinearMap.toContinuousLinearMap‖ ^ 2 • innerₗ (⋀[ℝ]^k V) := by
    apply (b.exteriorPower k).toBasis.ext
    intro I
    apply (b.exteriorPower k).toBasis.ext
    intro J
    change ⟪S (b.exteriorPower k I), S (b.exteriorPower k J)⟫ =
      ‖vol.toLinearMap.toContinuousLinearMap‖ ^ 2 *
        ⟪b.exteriorPower k I, b.exteriorPower k J⟫
    rw [shared_hodgeStar_basis b vol hkl, shared_hodgeStar_basis b vol hkl,
      real_inner_smul_left, real_inner_smul_right, OrthonormalBasis.inner_eq_ite,
      OrthonormalBasis.inner_eq_ite, norm_volume_eq_norm_apply_topVector b vol.toLinearMap]
    by_cases h : I = J
    · subst J
      simp only [ite_true, mul_one]
      have hs : (Set.powersetCard.sign I : ℝ) * (Set.powersetCard.sign I : ℝ) = 1 := by
        norm_cast
        simp only [Int.units_mul_self, Units.val_one]
      rw [Real.norm_eq_abs, sq_abs]
      calc
        _ = (vol b.toBasis.topVector) ^ 2 *
            ((Set.powersetCard.sign I : ℝ) * (Set.powersetCard.sign I : ℝ)) := by ring
        _ = _ := by
          rw [hs, mul_one]
          rfl
    · simp only [Equiv.apply_eq_iff_eq, h, ite_false, mul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun he u) v

end exteriorPower
