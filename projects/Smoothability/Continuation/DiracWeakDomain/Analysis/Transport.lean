import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! # Transport of an actual weak-domain equality

Receiving proof. The domain equality is transported using
four commuting squares and the actual Hilbert isometries; no new operator or
weak-domain invariant is defined here.
-/

noncomputable section

namespace Smoothability.DiracWeakDomain

variable {𝕜 V W H K V' W' H' K' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [NormedAddCommGroup W'] [NormedSpace 𝕜 W']
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
  [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']

/-- A weak-domain equality is unchanged under the actual H1 equivalences and
L2 isometries when the inclusions and both operators commute with them. -/
theorem weak_domain_iff_transport
    (i : V →L[𝕜] H) (D : V →L[𝕜] K)
    (j : W →L[𝕜] K) (E : W →L[𝕜] H)
    (i' : V' →L[𝕜] H') (D' : V' →L[𝕜] K')
    (j' : W' →L[𝕜] K') (E' : W' →L[𝕜] H')
    (eV : V ≃L[𝕜] V') (eW : W ≃L[𝕜] W')
    (eH : H ≃ₗᵢ[𝕜] H') (eK : K ≃ₗᵢ[𝕜] K')
    (hi : ∀ v, i' (eV v) = eH (i v))
    (hD : ∀ v, D' (eV v) = eK (D v))
    (hj : ∀ w, j' (eW w) = eK (j w))
    (hE : ∀ w, E' (eW w) = eH (E w))
    (hdom : ∀ x y, (∀ v, inner 𝕜 (D v) x = inner 𝕜 (i v) y) ↔
      ∃ w, j w = x ∧ E w = y)
    (x : K') (y : H') :
    (∀ v : V', inner 𝕜 (D' v) x = inner 𝕜 (i' v) y) ↔
      ∃ w : W', j' w = x ∧ E' w = y := by
  constructor
  · intro hweak
    have hweakOriginal : ∀ v : V,
        inner 𝕜 (D v) (eK.symm x) = inner 𝕜 (i v) (eH.symm y) := by
      intro v
      have hv := hweak (eV v)
      rw [hD v, hi v, eK.inner_map_eq_flip, eH.inner_map_eq_flip] at hv
      exact hv
    obtain ⟨w, hjw, hEw⟩ := (hdom (eK.symm x) (eH.symm y)).mp hweakOriginal
    refine ⟨eW w, ?_, ?_⟩
    · rw [hj w, hjw, eK.apply_symm_apply]
    · rw [hE w, hEw, eH.apply_symm_apply]
  · rintro ⟨w, rfl, rfl⟩ v
    obtain ⟨v, rfl⟩ := eV.surjective v
    obtain ⟨w, rfl⟩ := eW.surjective w
    rw [hD v, hj w, hi v, hE w, eK.inner_map_map, eH.inner_map_map]
    exact ((hdom (j w) (E w)).mpr ⟨w, rfl, rfl⟩) v

end Smoothability.DiracWeakDomain
