/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.Section
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Finite decomposition of C1 sections

A compact base allows every C1 section to be expressed as a finite sum of
smooth sections with C1 scalar coefficients. This is an exact decomposition,
not an approximation or a claim that the original section is smooth.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.VectorBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

theorem exists_local_smooth_section_decomposition_of_contMDiff_one
    (X : Cₛ^1⟮I; F, V⟯) (p : M) :
    ∃ (a : Fin (Module.finrank ℝ F) → C^1⟮I, M; ℝ⟯)
      (Y : Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F, V⟯),
      ∀ᶠ x in 𝓝 p, X x = ∑ i, a i x • Y i x := by
  let e := trivializationAt F V p
  let b := Module.finBasis ℝ F
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt F V p
  have hframe := e.isLocalFrameOn_localFrame_baseSet I (∞ : ℕ∞ω) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e.open_baseSet he
  obtain ⟨χ, -, hχsupport⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp
    (e.open_baseSet.mem_nhds he)
  let a : Fin (Module.finrank ℝ F) → M → ℝ :=
    fun i x => χ x * e.localFrameCoeff I b i x (X x)
  have ha (i) : ContMDiff I 𝓘(ℝ) 1 (a i) := by
    intro x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · exact (χ.contMDiff.of_le (by decide)).contMDiffAt.mul
        (contMDiffAt_localFrameCoeff b (hχsupport hx) X.contMDiff.contMDiffAt i)
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [a, hy, zero_mul, Pi.zero_apply]
  refine ⟨fun i => ⟨a i, ha i⟩, Y, ?_⟩
  filter_upwards [hY, χ.eventuallyEq_one, e.open_baseSet.mem_nhds he] with x hYx hχx hx
  change X x = ∑ i, (χ x * e.localFrameCoeff I b i x (X x)) • Y i x
  simp only [show χ x = 1 from hχx, one_mul]
  simp_rw [hYx, e.localFrameCoeff_apply_of_mem_baseSet b hx]
  simpa only [e.localFrame_apply_of_mem_baseSet b hx] using
    ((e.basisAt b hx).sum_repr (X x)).symm

theorem exists_smooth_section_decomposition_of_contMDiff_one [CompactSpace M]
    (X : Cₛ^1⟮I; F, V⟯) :
    ∃ (n : ℕ) (a : Fin n → C^1⟮I, M; ℝ⟯)
      (Y : Fin n → Cₛ^∞⟮I; F, V⟯), ∀ x, X x = ∑ i, a i x • Y i x := by
  classical
  choose a Y hloc using exists_local_smooth_section_decomposition_of_contMDiff_one X
  have hopen (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, X x = ∑ i, a p i x • Y p i x := by
    obtain ⟨U, hU, heq⟩ := Filter.Eventually.exists_mem (hloc p)
    obtain ⟨W, hWU, hW, hp⟩ := mem_nhds_iff.mp hU
    exact ⟨W, hW, hp, fun x hx => heq x (hWU hx)⟩
  choose U hU hp hUX using hopen
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  let S : Finset M := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hS (x : M) : ρ.finsupport x ⊆ S := by
    intro p hp
    apply (Set.Finite.mem_toFinset _).mpr
    exact ⟨x, (ρ.mem_finsupport x).mp hp⟩
  let J := S × Fin (Module.finrank ℝ F)
  let c : J → C^1⟮I, M; ℝ⟯ := fun j =>
    ⟨fun x => ρ j.1 x * a j.1 j.2 x,
      (ρ j.1).contMDiff.of_le (by decide) |>.mul (a j.1 j.2).contMDiff⟩
  let Z : J → Cₛ^∞⟮I; F, V⟯ := fun j => Y j.1 j.2
  have hsum (x : M) : X x = ∑ j : J, c j x • Z j x := by
    change X x = ∑ j : S × Fin (Module.finrank ℝ F),
      (ρ j.1 x * a j.1 j.2 x) • Y j.1 j.2 x
    rw [Fintype.sum_prod_type]
    simp_rw [mul_smul, ← Finset.smul_sum]
    calc
      X x = (∑ p ∈ S, ρ p x) • X x := by rw [ρ.sum_finsupport' x (mem_univ x) (hS x), one_smul]
      _ = ∑ p ∈ S, ρ p x • X x := Finset.sum_smul
      _ = ∑ p : S, ρ p x • X x := (Finset.sum_coe_sort S _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hz : ρ p x = 0
        · simp only [hz, zero_smul]
        · rw [hUX p x (hρ p (subset_tsupport _ hz))]
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, c ∘ e.symm, Z ∘ e.symm, fun x => ?_⟩
  rw [hsum x]
  exact Fintype.sum_equiv e _ _ (fun j => by simp)
end DifferentialGeometry.VectorBundle
