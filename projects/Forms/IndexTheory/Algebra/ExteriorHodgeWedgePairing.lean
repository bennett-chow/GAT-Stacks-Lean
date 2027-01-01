import IndexTheory.Algebra.ExteriorMusicalWedge

/-! # The normalized Hodge star realizes the geometric wedge pairing -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace exteriorPower
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem musical_top_eq_volume {m : ℕ} (hm : m = Module.finrank ℝ V)
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : ‖vol.toLinearMap.toContinuousLinearMap‖ = 1)
    (volForm : V [⋀^Fin m]→L[ℝ] ℝ)
    (hvolForm : ∀ w, (hm ▸ vol.toLinearMap) (ιMulti ℝ m w) = volForm w)
    (u : ⋀[ℝ]^m V) : musicalEquiv m u = ((hm ▸ vol.toLinearMap) u) • volForm := by
  classical
  subst m
  let b := stdOrthonormalBasis ℝ V
  let J : Set.powersetCard (Fin (Module.finrank ℝ V)) (Module.finrank ℝ V) :=
    ⟨Finset.univ, by simp⟩
  have hn : ‖b.toBasis.topVector‖ = 1 := by
    have he : (b.exteriorPower (Module.finrank ℝ V)) J = b.toBasis.topVector := by
      change (b.exteriorPower (Module.finrank ℝ V)).toBasis J = _
      rw [OrthonormalBasis.toBasis_exteriorPower]
      exact b.toBasis.topVector_eq_exteriorPower J
    rw [← he]
    exact (b.exteriorPower _).norm_eq_one J
  have hv : ‖vol b.toBasis.topVector‖ = 1 :=
    (norm_volume_eq_norm_apply_topVector b vol.toLinearMap).symm.trans hvol
  have hv0 : vol b.toBasis.topVector ≠ 0 := by
    intro hz
    simp [hz] at hv
  let t := vol.symm 1
  have ht : t = (vol b.toBasis.topVector)⁻¹ • b.toBasis.topVector := by
    apply vol.injective
    simp [t, hv0]
  have ht1 : ‖t‖ = 1 := by
    rw [ht, norm_smul, norm_inv, hv, hn]
    norm_num
  have htinner : ⟪t,t⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ht1]
    norm_num
  have hu (z : ⋀[ℝ]^(Module.finrank ℝ V) V) : z = vol z • t := by
    apply vol.injective
    simp [t]
  ext w
  rw [musicalEquiv_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← hvolForm w]
  change ⟪u, ιMulti ℝ _ w⟫ = vol u * vol (ιMulti ℝ _ w)
  conv_lhs => rw [hu u, hu (ιMulti ℝ _ w)]
  rw [real_inner_smul_left, real_inner_smul_right, htinner, mul_one]

/-- In arbitrary complementary degrees, the canonical Hodge star has exactly
`α ∧ *β = ⟨α,β⟩ vol`; no tensor-factorial normalization is hidden here. -/
theorem musical_wedge_hodgeStar_eq_inner_volume {k l : ℕ}
    (hB : Function.Bijective (innerₗ V))
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hvol : ‖vol.toLinearMap.toContinuousLinearMap‖ = 1)
    (hkl : k+l = Module.finrank ℝ V)
    (volForm : V [⋀^Fin (k+l)]→L[ℝ] ℝ)
    (hvolForm : ∀ w, (hkl ▸ vol.toLinearMap) (ιMulti ℝ (k+l) w) = volForm w)
    (u v : ⋀[ℝ]^k V) :
    ContinuousAlternatingMap.wedgeProduct (musicalEquiv k u)
      (musicalEquiv l (hodgeStar (innerₗ V) hB vol hkl v))
      (ContinuousLinearMap.mul ℝ ℝ) = ⟪u,v⟫ • volForm := by
  rw [← musicalEquiv_wedge, musical_top_eq_volume hkl vol hvol volForm hvolForm]
  congr 1
  change wedgePairing vol hkl u (hodgeStar (innerₗ V) hB vol hkl v) = _
  rw [← hodgeStar_inner, hodgeStar_inner_map, hvol]
  norm_num

end exteriorPower
