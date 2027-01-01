/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu initial-current restriction.
-/
import PatchLocal

/-! # Compact induction for invariant tests -/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (chartPullback contDiffOn_chartPullback)
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E V Y β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {m n : ℕ}
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)


omit [FiniteDimensional ℂ E] in
private theorem fixed_smul (f : C^∞⟮II, V; ℝ⟯) (σ : Form E V m)
    (hj : jPullback jPullbackSmooth σ = σ) :
    jPullback jPullbackSmooth (f • σ) = f • σ := by
  have e : jPullback jPullbackSmooth (f • σ) = f • jPullback jPullbackSmooth σ := by
    apply ContMDiffSection.ext
    intro x
    ext v
    rfl
  rw [e, hj]

variable [T2Space V] [SecondCountableTopology V]

/-- An additive assertion on invariant compactly supported forms is local.
Cut off the first open set with a plateau over the part not covered by
the second. The second support is compactly contained in its open set. -/
theorem compact_test_induction (P : Form E V m → Prop) (hzero : P 0)
    (hadd : ∀ σ τ : Form E V m, IsTestForm σ → IsTestForm τ → P σ → P τ → P (σ + τ))
    (hlocal : ∀ x : V, ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      ∀ K : Set V, IsCompact K → K ⊆ U → ∀ σ : Form E V m, VanishesOff σ K →
        jPullback jPullbackSmooth σ = σ → P σ)
    (σ : TestForm E V m) (hσ : jPullback jPullbackSmooth σ.val = σ.val) : P σ.val := by
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let Q := fun S : Set V => ∃ U : Set V, IsOpen U ∧ S ⊆ U ∧
    ∀ K : Set V, IsCompact K → K ⊆ U → ∀ τ : Form E V m, VanishesOff τ K →
      jPullback jPullbackSmooth τ = τ → P τ
  obtain ⟨K, hK, hs⟩ := σ.property
  suffices Q K by
    obtain ⟨_, _, i, h⟩ := this
    exact h K hK i σ.val hs hσ
  refine hK.induction_on ?_ ?_ ?_ ?_
  · refine ⟨∅, isOpen_empty, subset_rfl, ?_⟩
    intro A _ ha τ ht _
    have e : τ = 0 := ContMDiffSection.ext fun x => ht x (fun hx => ha hx)
    exact e.symm ▸ hzero
  · rintro _ _ h ⟨U, ho, i, H⟩
    exact ⟨U, ho, h.trans i, H⟩
  · rintro _ _ ⟨U, hu, iu, pu⟩ ⟨W, hw, iw, pw⟩
    refine ⟨U ∪ W, hu.union hw, union_subset_union iu iw, ?_⟩
    intro A hA ha τ ht hj
    have hB : IsCompact (A \ W) := hA.diff hw
    have hbu : A \ W ⊆ U := fun _ h => (ha h.1).resolve_right h.2
    obtain ⟨L, hl, ib, il⟩ := exists_compact_between hB hu hbu
    obtain ⟨f, h₁, h₀, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      II (n := ⊤) hB.isClosed ib
    let R := A \ interior {x | f x = 1}
    have hr : IsCompact R := hA.diff isOpen_interior
    have ir : R ⊆ W := by
      intro x hx
      by_contra h
      exact hx.2 (mem_interior_iff_mem_nhds.mpr (h₁.filter_mono
        (nhds_le_nhdsSet (show x ∈ A \ W from ⟨hx.1, h⟩))))
    have v₁ : VanishesOff (f • τ) L := by
      intro x hx
      change f x • τ x = 0
      rw [h₀ x hx, zero_smul]
    have v₂ : VanishesOff ((1 - f) • τ) R := by
      intro x hx
      change ((1 : ℝ) - f x) • τ x = 0
      by_cases h : x ∈ A
      · have eq : f x = 1 := interior_subset (s := {y | f y = 1})
          (Classical.byContradiction fun a => hx ⟨h, a⟩)
        rw [eq, sub_self, zero_smul]
      rw [ht x h, smul_zero]
    have eq := hadd _ _ ⟨L, hl, v₁⟩ ⟨R, hr, v₂⟩
      (pu L hl il _ v₁ (fixed_smul f τ hj)) (pw R hr ir _ v₂ (fixed_smul _ τ hj))
    rw [← add_smul, add_sub_cancel, one_smul] at eq
    exact eq
  intro x _
  obtain ⟨U, h, hx, H⟩ := hlocal x
  exact ⟨U, mem_nhdsWithin_of_mem_nhds (h.mem_nhds hx), U, h, subset_rfl, H⟩

end MMPCheck.Projective
end
