/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.PartialMaps
import RicciFlow.CheegerNaber2015.VolumeScales.Counting

/-! Radial marking excludes distant collisions and localizes each adjacent collision
to the collar on which the two corrected shell maps coincide. -/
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

/-- Arbitrary finite chains, indexed from outermost to innermost. Only adjacent corrected
maps need agree on collars. The two end patches may extend beyond their usual core in the
outward and inward directions respectively. -/
theorem exists_glued_dyadic_shell_chain (α N : ℕ)
    (e : Fin (N + 1) → PartialDiffeomorph I J X Y n) (S : Fin (N + 1) → Set X)
    (ρ : X → ℝ) (d : Y → ℝ) (ho : ∀ i, IsOpen (S i)) (hs : ∀ i, S i ⊆ (e i).source)
    (hlo : ∀ i : Fin (N + 1), i.val < N → ∀ x ∈ S i, (11/16)*dyadicRadius (α+i) ≤ ρ x)
    (hhi : ∀ i : Fin (N + 1), 0 < i.val → ∀ x ∈ S i, ρ x ≤ (23/16)*dyadicRadius (α+i))
    (hmark : ∀ i x, x ∈ S i → |d (e i x) - ρ x| ≤ dyadicRadius (α+i)/128)
    (hmatch : ∀ i j : Fin (N + 1), i.val + 1 = j.val → ∀ x,
      ρ x ∈ Icc ((21/32)*dyadicRadius (α+i)) ((3/4)*dyadicRadius (α+i)) →
      x ∈ (e j).source ∧ e i x = e j x) :
    ∃ P : PartialDiffeomorph I J X Y n,
      P.source = ⋃ i, S i ∧ P.target = ⋃ i, e i '' S i ∧
      (∀ i x, x ∈ S i → P x = e i x) ∧
      ∀ i y, y ∈ e i '' S i → P.symm y = (e i).symm y := by
  let R (i : Fin (N + 1)) := dyadicRadius (α+i)
  have hpair (i j : Fin (N + 1)) (hij : i < j) (x : X) (hx : x ∈ S i) (y : X) (hy : y ∈ S j) :
      e i x = e j y ↔ x = y := by
    have hL : 11/16*R i ≤ ρ x := hlo i (by omega) x hx
    have hU : ρ y ≤ 23/16*R j := hhi j (by omega) y hy
    have hP : 0 < R i := dyadicRadius_pos _
    have h₁ := abs_le.mp (hmark i x hx)
    have h₂ := abs_le.mp (hmark j y hy)
    change -(R i / 128) ≤ _ ∧ _ ≤ R i / 128 at h₁
    change -(R j / 128) ≤ _ ∧ _ ≤ R j / 128 at h₂
    by_cases ha : i.val+1 = j.val
    · have hadd : α+j.val = α+i.val+1 := by omega
      have hr : R j = R i/2 := by simp only [R,hadd,dyadicRadius,pow_succ]; ring
      have hmem (hh : ρ x ≤ 3/4*R i) := hmatch i j ha x
        (show ρ x ∈ Icc (21/32*R i) (3/4*R i) from ⟨by linarith,hh⟩)
      constructor
      · intro hxy
        rw [hxy] at h₁
        obtain ⟨hsrc,hE⟩ := hmem (by linarith)
        exact (e j).injOn hsrc (hs j hy) (hE.symm.trans hxy)
      · rintro rfl
        exact (hmem (by linarith)).2
    · have hd : α+i.val+2 ≤ α+j.val := by omega
      have hh := dyadicRadius_antitone hd
      have ht : R j ≤ R i/4 := by
        apply hh.trans_eq
        change (1/2:ℝ)^(α+i.val+2) = (1/2:ℝ)^(α+i.val)/4
        rw [pow_add]; ring
      constructor
      · intro he
        rw [he] at h₁
        exfalso; linarith
      · rintro rfl
        exfalso; linarith
  apply exists_glued_partialDiffeomorph 0 e S ho hs
  intro i j x hx y hy
  rcases lt_trichotomy i j with h|rfl|h
  · exact hpair i j h x hx y hy
  · exact ⟨(e i).injOn (hs i hx) (hs i hy),congrArg _⟩
  · exact eq_comm.trans ((hpair j i h y hy x hx).trans eq_comm)

end DifferentialGeometry.FourManifold
