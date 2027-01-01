/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Finite-order chart jets on a compact target

Actual scalar jets in finitely many preferred coordinate charts control the
jets on a compact target of another preferred chart. The comparison constant
is chosen before the function and its nonnegative input bound. Only the same
finite differentiability order is required. Compactness is used on the genuine
chart overlaps; no covariant derivatives, partition factors or higher input
regularity are introduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

private theorem compact_transition_bound (m : ℕ) [IsManifold I m M]
    (a b : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I a).target)
    {T : Set M} (hT : IsCompact T) (hTb : T ⊆ (extChartAt I b).source) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ T ∩ ((extChartAt I a).symm '' K), ∀ q : ℕ, q ≤ m →
      ‖iteratedFDeriv ℝ q (extChartAt I a ∘ (extChartAt I b).symm)
        (extChartAt I b x)‖ ≤ D := by
  let A := T ∩ ((extChartAt I a).symm '' K)
  let Ω := (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' (extChartAt I a).source
  have hAc : IsCompact A := hT.inter_right
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)).isClosed
  have hAβ : A ⊆ (extChartAt I b).source := fun x hx => hTb hx.1
  have hAα : A ⊆ (extChartAt I a).source := by
    rintro x ⟨_, v, hv, rfl⟩
    exact (extChartAt I a).map_target (hKt hv)
  have hβAc : IsCompact (extChartAt I b '' A) :=
    hAc.image_of_continuousOn ((continuousOn_extChartAt b).mono hAβ)
  have hΩ : IsOpen Ω := (continuousOn_extChartAt_symm b).isOpen_inter_preimage
    (isOpen_extChartAt_target b) (isOpen_extChartAt_source a)
  have hsub : extChartAt I b '' A ⊆ Ω := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨(extChartAt I b).map_source (hAβ hx), ?_⟩
    change (extChartAt I b).symm (extChartAt I b x) ∈ (extChartAt I a).source
    rw [(extChartAt I b).left_inv (hAβ hx)]
    exact hAα hx
  have hτ : ContDiffOn ℝ m (extChartAt I a ∘ (extChartAt I b).symm) Ω :=
    contDiffOn_ext_coord_change a b
  have hb (q : Fin (m + 1)) : ∃ C : ℝ, ∀ y ∈ extChartAt I b '' A,
      ‖iteratedFDeriv ℝ q (extChartAt I a ∘ (extChartAt I b).symm) y‖ ≤ C :=
    hβAc.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hτ hΩ
        (by exact_mod_cast (show q.val ≤ m by omega))).mono hsub)
  choose C hC using hb
  let D := 1 + ∑ q : Fin (m + 1), max 0 (C q)
  have hsum : 0 ≤ ∑ q : Fin (m + 1), max 0 (C q) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨D, by dsimp [D]; linarith, ?_⟩
  intro x hx q hq
  let k : Fin (m + 1) := ⟨q, by omega⟩
  have hsingle := Finset.single_le_sum (f := fun i : Fin (m + 1) => max 0 (C i))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ k)
  exact (hC k _ ⟨x, hx, rfl⟩).trans
    ((le_max_right 0 (C k)).trans (by dsimp [D]; linarith))

omit [T2Space M] in
private theorem chart_jet_chain_bound (m : ℕ) [IsManifold I m M]
    (a b : M) {x : M} (hxa : x ∈ (extChartAt I a).source)
    (hxb : x ∈ (extChartAt I b).source)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    {B D : ℝ} (hD : 1 ≤ D) {q : ℕ} (hq : q ≤ m)
    (houter : ∀ i : ℕ, i ≤ q →
      ‖iteratedFDeriv ℝ i (φ ∘ (extChartAt I a).symm) (extChartAt I a x)‖ ≤ B)
    (hinner : ∀ i : ℕ, 1 ≤ i → i ≤ q →
      ‖iteratedFDeriv ℝ i (extChartAt I a ∘ (extChartAt I b).symm)
        (extChartAt I b x)‖ ≤ D) :
    ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I b).symm) (extChartAt I b x)‖ ≤
      q.factorial * B * D ^ q := by
  let Ω := (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' (extChartAt I a).source
  have hΩ : IsOpen Ω := (continuousOn_extChartAt_symm b).isOpen_inter_preimage
    (isOpen_extChartAt_target b) (isOpen_extChartAt_source a)
  have hxΩ : extChartAt I b x ∈ Ω := by
    refine ⟨(extChartAt I b).map_source hxb, ?_⟩
    change (extChartAt I b).symm (extChartAt I b x) ∈ (extChartAt I a).source
    rwa [(extChartAt I b).left_inv hxb]
  have hτ : ContDiffOn ℝ m (extChartAt I a ∘ (extChartAt I b).symm) Ω :=
    contDiffOn_ext_coord_change a b
  have hφα : ContDiffOn ℝ m (φ ∘ (extChartAt I a).symm) (extChartAt I a).target :=
    (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  have hmap : MapsTo (extChartAt I a ∘ (extChartAt I b).symm) Ω (extChartAt I a).target :=
    fun y hy => (extChartAt I a).map_source hy.2
  have heq : EqOn (φ ∘ (extChartAt I b).symm)
      ((φ ∘ (extChartAt I a).symm) ∘
        (extChartAt I a ∘ (extChartAt I b).symm)) Ω := by
    intro y hy
    simp only [Function.comp_apply, (extChartAt I a).left_inv hy.2]
  have hjet := ((heq.eventuallyEq_of_mem (hΩ.mem_nhds hxΩ)).iteratedFDeriv ℝ q).eq_of_nhds
  rw [hjet]
  rw [← iteratedFDerivWithin_of_isOpen q hΩ hxΩ]
  apply norm_iteratedFDerivWithin_comp_le hφα hτ (by exact_mod_cast hq)
    (isOpen_extChartAt_target a).uniqueDiffOn hΩ.uniqueDiffOn hmap hxΩ
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i (isOpen_extChartAt_target a) (hmap hxΩ)]
    simpa only [Function.comp_apply, (extChartAt I b).left_inv hxb] using houter i hi
  · intro i hi hiq
    rw [iteratedFDerivWithin_of_isOpen i hΩ hxΩ]
    exact (hinner i hi hiq).trans (le_self_pow₀ hD (by omega))


/-- Actual finite-order input chart jets on finitely many coordinate cores
control the jets on a compact target of another actual chart. The constant is
chosen before the function and its bound; no higher input derivative is needed. -/
theorem exists_compact_target_chart_jet_bound
    (m : ℕ) [IsManifold I m M] {ι : Type*} [Finite ι]
    (a : ι → M) (b : M) (K : ι → Set E)
    (hK : ∀ j, IsCompact (K j))
    (hKt : ∀ j, K j ⊆ (extChartAt I (a j)).target)
    {T : Set M} (hT : IsCompact T) (hTb : T ⊆ (extChartAt I b).source)
    (hcover : ∀ x ∈ T, ∃ j, x ∈ (extChartAt I (a j)).symm '' K j) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) m φ →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j, ∀ y ∈ K j, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (a j)).symm) y‖ ≤ B) →
      ∀ x ∈ T, ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I b).symm) (extChartAt I b x)‖ ≤ C * B := by
  classical
  let := Fintype.ofFinite ι
  have hconstants (j : ι) := compact_transition_bound m (a j) b (hK j) (hKt j) hT hTb
  choose D hDone hDb using hconstants
  let C := 1 + ∑ j : ι, (m.factorial : ℝ) * D j ^ m
  have hn (j : ι) : 0 ≤ (m.factorial : ℝ) * D j ^ m := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact pow_nonneg (by linarith [hDone j]) _
  have hsum : 0 ≤ ∑ j : ι, (m.factorial : ℝ) * D j ^ m :=
    Finset.sum_nonneg (fun j _ => hn j)
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro φ hφ B hB hb x hx q hq
  obtain ⟨j, hxj⟩ := hcover x hx
  have hxa : x ∈ (extChartAt I (a j)).source := by
    rcases hxj with ⟨v, hv, rfl⟩
    exact (extChartAt I (a j)).map_target (hKt j hv)
  have hxK : extChartAt I (a j) x ∈ K j := by
    rcases hxj with ⟨v, hv, rfl⟩
    rwa [(extChartAt I (a j)).right_inv (hKt j hv)]
  have hchain := chart_jet_chain_bound m (a j) b hxa (hTb hx) hφ (hDone j) hq
    (fun i hi => hb j _ hxK i (hi.trans hq))
    (fun i _ hi => hDb j x ⟨hx, hxj⟩ i (hi.trans hq))
  have hcoef : (q.factorial : ℝ) * D j ^ q ≤ (m.factorial : ℝ) * D j ^ m :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hq)
      (pow_le_pow_right₀ (hDone j) hq)
      (pow_nonneg (by linarith [hDone j]) _) (Nat.cast_nonneg _)
  have hsingle := Finset.single_le_sum (f := fun k : ι => (m.factorial : ℝ) * D k ^ m)
    (fun k _ => hn k) (Finset.mem_univ j)
  have hlarge : (m.factorial : ℝ) * D j ^ m ≤ C := by dsimp [C]; linarith
  calc
    ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I b).symm) (extChartAt I b x)‖
        ≤ (q.factorial : ℝ) * B * D j ^ q := hchain
    _ = ((q.factorial : ℝ) * D j ^ q) * B := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_right (hcoef.trans hlarge) hB

end ChartedSpace
