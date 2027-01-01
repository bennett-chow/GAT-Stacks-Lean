/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.NoetherianSpace
import Mathlib.Tactic.Choose

/-! # Equations for the complement of the chosen Zariski open

The prescribed open may be smaller than the full isomorphism locus.
Use an extra factor of a degree-one coordinate to retain the exact
nonvanishing locus when making the degrees equal.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MMPCheck.Projective

universe u

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {β : Type*} (v : β → A)
    (hv : ∀ b, v b ∈ 𝒜 1) (ha : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    {X : Scheme.{u}} (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (U : X.Opens)

include hv ha in
private lemma open_equation_at (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : A) (b : β), f ∈ 𝒜 n ∧
      x ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (f * v b) ∧ i ⁻¹ᵁ Proj.basicOpen 𝒜 (f * v b) ≤ U := by
  obtain ⟨V, hV, he⟩ := i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  have hx' : i x ∈ (⟨V, hV⟩ : (Proj 𝒜).Opens) := by
    change x ∈ i ⁻¹' V
    rwa [he]
  obtain ⟨_, ⟨f, rfl⟩, hf, hfV⟩ :=
    Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜) hx'
  rw [Proj.basicOpen_eq_iSup_proj 𝒜 f] at hf hfV
  obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hf
  have hcov := Proj.iSup_basicOpen_eq_top' 𝒜 v (fun b => ⟨1, hv b⟩) ha
  have hmem : i x ∈ ⨆ b, Proj.basicOpen 𝒜 (v b) := by
    rw [hcov]
    exact Opens.mem_top _
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hmem
  refine ⟨n, GradedRing.proj 𝒜 n f, b, (DirectSum.decompose 𝒜 f n).property, ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hn, hb⟩
  intro y hy
  rw [Proj.basicOpen_mul] at hy
  change y ∈ (U : Set X)
  rw [← he]
  exact hfV (Opens.mem_iSup.mpr ⟨n, hy.1⟩)

include hv ha in
/-- A single positive degree and finitely many homogeneous tests for
the prescribed open, in the row format of the normalized weight proof.
No open chart or component of its complement is omitted. -/
theorem open_equations [NoetherianSpace X] :
    ∃ (L : Type u) (_ : Fintype L) (N : ℕ), 0 < N ∧ ∃ g : L → Unit → A,
      (∀ r l, g r l ∈ 𝒜 N) ∧
      ∀ x : X, x ∈ U ↔ ∃ r l, x ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r l) := by
  classical
  let S : Set X := U
  choose n f b h using fun x : S => open_equation_at 𝒜 v hv ha i U x.val x.property
  let W := fun x : S => i ⁻¹ᵁ Proj.basicOpen 𝒜 (f x * v (b x))
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover
    (fun x : S => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (h ⟨x, hx⟩).2.1⟩)
  let N := s.sup n + 1
  have hN (x : ↥s) : n x.val < N := Nat.lt_succ_of_le (Finset.le_sup x.property)
  let g := fun (x : ↥s) (_ : Unit) => f x.val * v (b x.val) ^ (N - n x.val)
  have hop (x : ↥s) (l : Unit) : i ⁻¹ᵁ Proj.basicOpen 𝒜 (g x l) = W x.val := by
    dsimp only [W, g]
    rw [Proj.basicOpen_mul, Proj.basicOpen_pow _ _ _ (Nat.sub_pos_of_lt (hN x)),
      Proj.basicOpen_mul]
  refine ⟨↥s, inferInstance, N, Nat.succ_pos _, g, ?_, ?_⟩
  · intro x l
    have hd := SetLike.mul_mem_graded (h x.val).1
      (SetLike.pow_mem_graded (N - n x.val) (hv (b x.val)))
    simpa only [g, smul_eq_mul, mul_one, Nat.add_sub_of_le (hN x).le] using hd
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, hx'⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine ⟨⟨y, hy⟩, (), ?_⟩
    rw [hop ⟨y, hy⟩ ()]
    exact hx'
  rintro ⟨y, l, hy⟩
  rw [hop y l] at hy
  exact (h y.val).2.2 hy

end MMPCheck.Projective
