/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Transport

/-! The actual maps in adjacent corrected parameters agree on the physical overlap. -/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open VolumeScales
variable {E H E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] {N : ℕ}
  {X : Fin (N + 1) → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  (T : ∀ j : Fin N, X j.castSucc ≃ₘ⟮I, I⟯ X j.succ)
  (D : X 0 ≃ₘ⟮I, I⟯ X 0)
  (J : ∀ j : Fin N, X j.castSucc ≃ₘ⟮I, I⟯ X j.castSucc)
  (e : ∀ i, PartialDiffeomorph I I' (X i) Y ∞)

/-- An original shell map expressed in the common outer model with a single preceding
transition correction and the accumulated exact changes of units. -/
def correctedDyadicShellMap (i : Fin (N + 1)) : PartialDiffeomorph I I' (X 0) Y ∞ :=
  (correctedDyadicShellParameter T D J i).toPartialDiffeomorph.trans (e i)

variable (ρ : ∀ i, X i → ℝ) {α : ℕ}

theorem correctedDyadicShellMap_agrees
    (hD : ∀ x, ρ 0 (D x) = ρ 0 x / dyadicRadius α)
    (hT : ∀ j x, ρ j.succ (T j x) = 2 * ρ j.castSucc x)
    (hJ : ∀ j x, ρ j.castSucc x < 1 / 2 → J j x = x)
    (htr : ∀ j z, ρ j.castSucc z ∈ Icc (21 / 32) (3 / 4) →
      T j (J j z) ∈ (e j.succ).source ∧ e j.castSucc z = e j.succ (T j (J j z)))
    (i k : Fin (N + 1)) (hik : i.val + 1 = k.val) (x : X 0)
    (hx : ρ 0 x ∈ Icc ((21 / 32) * dyadicRadius (α + i)) ((3 / 4) * dyadicRadius (α + i))) :
    x ∈ (correctedDyadicShellMap T D J e k).source ∧
      correctedDyadicShellMap T D J e i x = correctedDyadicShellMap T D J e k x := by
  let j : Fin N := ⟨i,by omega⟩
  have hi : j.castSucc = i := Fin.ext rfl
  have hk : j.succ = k := Fin.ext hik
  rw [← hi,← hk]
  let z := dyadicShellParameter T D j.castSucc x
  have hz : ρ j.castSucc z ∈ Icc (21/32) (3/4) := by
    rw [show ρ j.castSucc z = _ from dyadicShellParameter_radius T D ρ hD hT _ x]
    exact ⟨(le_div_iff₀ (dyadicRadius_pos _)).mpr hx.1,
      (div_le_iff₀ (dyadicRadius_pos _)).mpr hx.2⟩
  obtain ⟨hs,he⟩ := htr j z hz
  refine ⟨⟨trivial,hs⟩,?_⟩
  change e j.castSucc (correctedDyadicShellParameter T D J j.castSucc x) = _
  rw [correctedDyadicShellParameter_eq_on_lower_band T D J ρ hD hT hJ j.castSucc x hx.2]
  exact he

end DifferentialGeometry.FourManifold
