/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.PartialMaps
import Mathlib.Analysis.SpecificLimits.Basic

/-! Joining an unbounded outward sequence of dyadic annuli on one open end. -/
noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
variable {E E' H H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
  {n : WithTop ℕ∞}

/-- Outward dyadic cores overlap in a strict subcollar of the transition band. A marked
map can only identify points in adjacent cores inside that transition band. -/
theorem exists_glued_outward_dyadic_chain (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (hdouble : ∀ i, s (i + 1) = 2 * s i) (ρ : X → ℝ) (hρ : Continuous ρ) (d : Y → ℝ)
    (e : ℕ → PartialDiffeomorph I J X Y n)
    (hsour : ∀ i x, ρ x ∈ Ioo (11 / 16 * s i) (23 / 16 * s i) → x ∈ (e i).source)
    (hmark : ∀ i x, ρ x ∈ Ioo (11 / 16 * s i) (23 / 16 * s i) → |d (e i x) - ρ x| ≤ s i / 128)
    (hmatch : ∀ i x, ρ x ∈ Icc (21 / 32 * s (i + 1)) (3 / 4 * s (i + 1)) →
      x ∈ (e i).source ∧ e (i + 1) x = e i x) :
    ∃ P : PartialDiffeomorph I J X Y n,
      P.source = ρ ⁻¹' Ioi (11 / 16 * s 0) ∧
      P.target = ⋃ i, e i '' (ρ ⁻¹' Ioo (11 / 16 * s i) (23 / 16 * s i)) ∧
      ∀ i x, ρ x ∈ Ioo (11 / 16 * s i) (23 / 16 * s i) → P x = e i x := by
  let S (i : ℕ) := ρ ⁻¹' Ioo (11/16*s i) (23/16*s i)
  have hmono : Monotone s := monotone_nat_of_le_succ (fun i => by rw [hdouble]; linarith [hs i])
  have hpair (i j : ℕ) (hij : i < j) (x : X) (hx : x ∈ S j) (y : X) (hy : y ∈ S i) :
      e j x = e i y ↔ x = y := by
    have hL : 11/16*s j < ρ x := hx.1
    have hU : ρ y < 23/16*s i := hy.2
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hmark j x hx)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hmark i y hy)
    by_cases ha : i+1 = j
    · subst j
      have hmem (hh : ρ x ≤ 3/4*s (i+1)) := hmatch i x
        (show ρ x ∈ Icc (21/32*s (i+1)) (3/4*s (i+1)) from ⟨by linarith [hs (i+1)],hh⟩)
      constructor
      · intro he
        rw [he] at h₁ h₂
        obtain ⟨hsrc,hE⟩ := hmem (by linarith [hdouble i,hs i])
        exact (e i).injOn hsrc (hsour i y hy) (hE.symm.trans he)
      · rintro rfl
        exact (hmem (by linarith [hdouble i,hs i])).2
    · have hh := hmono (show i+1+1 ≤ j by omega)
      rw [hdouble (i+1),hdouble i] at hh
      constructor
      · intro he
        rw [he] at h₁ h₂
        exfalso; linarith [hs i]
      · rintro rfl
        exfalso; linarith [hs i]
  obtain ⟨P,hsrc,htar,hP,_⟩ := exists_glued_partialDiffeomorph 0 e S
    (fun _ => isOpen_Ioo.preimage hρ) (fun i _ hx => hsour i _ hx) (by
      intro i j x hx y hy
      rcases lt_trichotomy i j with h|rfl|h
      · exact eq_comm.trans ((hpair i j h y hy x hx).trans eq_comm)
      · exact ⟨(e i).injOn (hsour i x hx) (hsour i y hy),congrArg _⟩
      · exact hpair j i h x hx y hy)
  refine ⟨P,hsrc.trans ?_,htar,hP⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hmono (Nat.zero_le i)) (by norm_num)) hi.1
  · intro hx
    have hpow (i : ℕ) : s i = (2:ℝ)^i * s 0 := by
      induction i with
      | zero => simp
      | succ i ih => rw [hdouble,ih,pow_succ]; ring
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (ρ x / s 0) (by norm_num : (1:ℝ)<2)
    have hex : ∃ i, ρ x < 23/16*s i := ⟨i,by
      have hu := (div_lt_iff₀ (hs 0)).mp hi
      rw [← hpow i] at hu
      linarith [hs i]⟩
    classical
    let k := Nat.find hex
    have hk : ρ x < 23/16*s k := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨k,?_,hk⟩
    cases he : k with
    | zero => simpa [he] using (show 11/16*s 0 < ρ x from hx)
    | succ j =>
      have hj : ¬ρ x < 23/16*s j := Nat.find_min hex (show j < k by omega)
      rw [hdouble]
      linarith [hs j,le_of_not_gt hj]

end DifferentialGeometry.FourManifold
