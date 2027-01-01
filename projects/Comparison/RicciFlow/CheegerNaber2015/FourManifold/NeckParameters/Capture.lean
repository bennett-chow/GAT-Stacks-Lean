/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Agreement

/-! Transport original unit-scale forward and inverse annulus markings along the chain. -/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open VolumeScales

theorem normalized_radius_in_dyadicNeckCore {α N : ℕ} {w t : ℝ} (hw : 0 ≤ w) (i : Fin (N + 1))
    (h : t ∈ Ioo (neckCoreLower α N w i) (neckCoreUpper α N w i)) :
    1 / 2 - w < t / dyadicRadius (α + i) ∧ t / dyadicRadius (α + i) < 2 + w := by
  have hL : (1/2-w)*dyadicRadius (α+i) ≤ neckCoreLower α N w i :=
    mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (dyadicRadius_pos _).le
  have hU : neckCoreUpper α N w i ≤ (2+w)*dyadicRadius (α+i) :=
    mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (dyadicRadius_pos _).le
  exact ⟨(lt_div_iff₀ (dyadicRadius_pos _)).mpr (hL.trans_lt h.1),
    (div_lt_iff₀ (dyadicRadius_pos _)).mpr (h.2.trans_le hU)⟩

variable {E H E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] {N : ℕ}
  {X : Fin (N + 1) → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  (T : ∀ j : Fin N, X j.castSucc ≃ₘ⟮I, I⟯ X j.succ)
  (D : X 0 ≃ₘ⟮I, I⟯ X 0)
  (J : ∀ j : Fin N, X j.castSucc ≃ₘ⟮I, I⟯ X j.castSucc)
  (e : ∀ i, PartialDiffeomorph I I' (X i) Y ∞) (ρ : ∀ i, X i → ℝ) (d : Y → ℝ) {α : ℕ}

private theorem physical_radial_error {a b r s : ℝ} (hr : 0 < r) (h : |a / r - b / r| ≤ s) :
    |a-b| ≤ s*r := by
  rwa [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h

/-- The marking loss is the sum of the raw shell error and twice one correction error.
The conclusions concern the original distance and do not depend on the chain length. -/
theorem exists_marked_neck_of_dyadic_parameters
    {ε η w : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hκ : ε + 2 * η ≤ 1 / 128)
    (hw : ε + 2 * η ≤ w) (hw' : w ≤ 1 / 8) (hρ : Continuous (ρ 0))
    (hD : ∀ x, ρ 0 (D x) = ρ 0 x / dyadicRadius α)
    (hT : ∀ j x, ρ j.succ (T j x) = 2 * ρ j.castSucc x)
    (hJ : ∀ j x, |ρ j.castSucc (J j x) - ρ j.castSucc x| ≤ η)
    (hid : ∀ j x, ρ j.castSucc x < 1 / 2 → J j x = x)
    (hf : ∀ i z, ρ i z ∈ Icc (1 / 4) 3 → z ∈ (e i).source ∧
      |d (e i z) / dyadicRadius (α + i) - ρ i z| ≤ ε)
    (hb : ∀ (i : Fin (N + 1)) y, d y / dyadicRadius (α + i) ∈ Icc (1 / 4) 3 → y ∈ (e i).target ∧
      |ρ i ((e i).symm y) - d y / dyadicRadius (α + i)| ≤ ε)
    (htr : ∀ j z, ρ j.castSucc z ∈ Icc (21 / 32) (3 / 4) →
      T j (J j z) ∈ (e j.succ).source ∧ e j.castSucc z = e j.succ (T j (J j z))) :
    ∃ P : PartialDiffeomorph I I' (X 0) Y ∞,
      P.source = ρ 0 ⁻¹' Ioo ((1 / 2 - w) * dyadicRadius (α + N)) ((2 + w) * dyadicRadius α) ∧
      d ⁻¹' Ioo ((1 / 2) * dyadicRadius (α + N)) (2 * dyadicRadius α) ⊆ P.target ∧
      P.target ⊆ d ⁻¹' Ioo ((1 / 2 - w - (ε + 2 * η)) * dyadicRadius (α + N))
        ((2 + w + (ε + 2 * η)) * dyadicRadius α) ∧
      ∀ i x, x ∈ dyadicNeckCore (ρ 0) α N w i → P x = correctedDyadicShellMap T D J e i x := by
  let A := correctedDyadicShellParameter T D J
  let P := correctedDyadicShellMap T D J e
  have hA := correctedDyadicShellParameter_radius T D J ρ hη hD hT hJ
  have h₀ : 0 ≤ w := by linarith
  have hF i x (hx : x ∈ dyadicNeckCore (ρ 0) α N w i) :
      A i x ∈ (e i).source ∧
      |d (e i (A i x)) / dyadicRadius (α+i) - ρ i (A i x)| ≤ ε := by
    have hc := normalized_radius_in_dyadicNeckCore h₀ i hx
    have ha := abs_le.mp (hA i x)
    change -(2*η) ≤ ρ i (A i x) - _ ∧ _ ≤ 2*η at ha
    exact hf i (A i x) ⟨by linarith,by linarith⟩
  apply exists_marked_dyadic_neck α N (by linarith) hw hκ (by linarith) P (ρ 0) d hρ
    (fun i _ hx => ⟨trivial,(hF i _ hx).1⟩) _ _
    (correctedDyadicShellMap_agrees T D J e ρ hD hT hid htr)
  · intro i x hx
    apply physical_radial_error (dyadicRadius_pos _)
    exact (abs_sub_le _ (ρ i (A i x)) _).trans (add_le_add (hF i x hx).2 (hA i x))
  · intro i y hy
    have hc := normalized_radius_in_dyadicNeckCore h₀ i hy
    obtain ⟨ht,he⟩ := hb i y ⟨by linarith,by linarith⟩
    refine ⟨⟨ht,trivial⟩,physical_radial_error (dyadicRadius_pos _) ?_⟩
    let z := (e i).symm y
    let x := (A i).symm z
    have ha := hA i x
    change |ρ i (A i ((A i).symm z)) - ρ 0 x / _| ≤ _ at ha
    rw [(A i).apply_symm_apply] at ha
    change |ρ 0 x / _ - d y / _| ≤ _
    rw [abs_sub_comm] at ha
    exact (abs_sub_le _ (ρ i z) _).trans ((add_le_add ha he).trans_eq (add_comm ..))

end DifferentialGeometry.FourManifold
