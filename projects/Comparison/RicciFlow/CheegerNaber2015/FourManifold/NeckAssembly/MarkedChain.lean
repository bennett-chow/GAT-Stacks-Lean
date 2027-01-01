/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.Bands

/-! Target capture and radial marking for arbitrarily long pasted dyadic necks. -/
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open VolumeScales
variable {E E' H H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
  {n : WithTop ℕ∞}

/-- The open model core at one scale. -/
def dyadicNeckCore {X : Type*} (ρ : X → ℝ) (α N : ℕ) (w : ℝ) (i : Fin (N + 1)) : Set X :=
  ρ ⁻¹' Ioo (neckCoreLower α N w i) (neckCoreUpper α N w i)

/-- A single diffeomorphism covers the whole original annulus. Its target fits inside the
prescribed slightly larger annulus. On each dyadic patch the map is exactly the corrected
local map, so all local smooth estimates transfer to the global neck. -/
theorem exists_marked_dyadic_neck (α N : ℕ) {w κ : ℝ} (hκ : 0 ≤ κ) (hκw : κ ≤ w)
    (hκ' : κ ≤ 1 / 128) (hw' : w ≤ 1 / 4)
    (e : Fin (N + 1) → PartialDiffeomorph I J X Y n) (ρ : X → ℝ) (d : Y → ℝ)
    (hρ : Continuous ρ)
    (hs : ∀ i, dyadicNeckCore ρ α N w i ⊆ (e i).source)
    (hf : ∀ i x, x ∈ dyadicNeckCore ρ α N w i →
      |d (e i x) - ρ x| ≤ κ * dyadicRadius (α + i))
    (hb : ∀ i y, d y ∈ Ioo (neckCoreLower α N w i) (neckCoreUpper α N w i) →
      y ∈ (e i).target ∧ |ρ ((e i).symm y) - d y| ≤ κ * dyadicRadius (α + i))
    (hm : ∀ i j : Fin (N + 1), i.val + 1 = j.val → ∀ x,
      ρ x ∈ Icc ((21 / 32) * dyadicRadius (α + i)) ((3 / 4) * dyadicRadius (α + i)) →
      x ∈ (e j).source ∧ e i x = e j x) :
    ∃ P : PartialDiffeomorph I J X Y n,
      P.source = ρ ⁻¹' Ioo ((1 / 2 - w) * dyadicRadius (α + N)) ((2 + w) * dyadicRadius α) ∧
      d ⁻¹' Ioo ((1 / 2) * dyadicRadius (α + N)) (2 * dyadicRadius α) ⊆ P.target ∧
      P.target ⊆ d ⁻¹' Ioo ((1 / 2 - w - κ) * dyadicRadius (α + N))
        ((2 + w + κ) * dyadicRadius α) ∧
      ∀ i x, x ∈ dyadicNeckCore ρ α N w i → P x = e i x := by
  let S := dyadicNeckCore ρ α N w
  have hr i : 0 < dyadicRadius (α + i) := dyadicRadius_pos _
  have ho i : IsOpen (S i) := isOpen_Ioo.preimage hρ
  obtain ⟨P,hP,hT,hfP,_⟩ := exists_glued_dyadic_shell_chain α N e S ρ d ho hs
    (fun i hi x hx => by simpa [neckCoreLower,hi.ne] using hx.1.le)
    (fun i hi x hx => by simpa [neckCoreUpper,hi.ne'] using hx.2.le)
    (fun i x hx => (hf i x hx).trans (by
      have h := mul_le_mul_of_nonneg_right hκ' (hr i).le
      linarith)) hm
  refine ⟨P,hP.trans (iUnion_dyadic_neck_cores ρ α N (hκ.trans hκw) hw'),?_,?_,hfP⟩
  · intro y hy
    obtain ⟨i,hL,hU⟩ := exists_dyadic_neck_core (α := α) (N := N) («ω» := w) (t := d y) hκ'
      ((mul_le_mul_of_nonneg_right (by linarith : 1/2-w+κ ≤ 1/2) (hr N).le).trans_lt hy.1)
      (hy.2.trans_le (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 2+w-κ)
        (dyadicRadius_pos α).le))
    have hz := mul_nonneg hκ (hr i).le
    obtain ⟨ht,hb'⟩ := hb i y ⟨by linarith,by linarith⟩
    have h := abs_le.mp hb'
    rw [hT]
    exact mem_iUnion.mpr ⟨i,(e i).symm y,⟨by linarith,by linarith⟩,(e i).right_inv ht⟩
  · intro y hy
    rw [hT] at hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    have h := abs_le.mp (hf i x hx)
    have hL := hx.1
    have hU := hx.2
    have hi := dyadicRadius_antitone (show α+i ≤ α+N by omega)
    have h₀ := dyadicRadius_antitone (show α ≤ α+i by omega)
    have hmL := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1/2-w-κ by linarith)
    have hmU := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2+w+κ by linarith)
    have hcL : (1/2-w)*dyadicRadius (α+i) ≤ neckCoreLower α N w i :=
      mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (hr i).le
    have hcU : neckCoreUpper α N w i ≤ (2+w)*dyadicRadius (α+i) :=
      mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (hr i).le
    exact ⟨by linarith,by linarith⟩

end DifferentialGeometry.FourManifold
