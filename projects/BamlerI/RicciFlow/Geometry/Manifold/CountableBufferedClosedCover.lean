/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CountableBufferedCover

/-! # A buffered relative spacetime cover retaining the terminal face -/
set_option autoImplicit false
noncomputable section
open Set Metric Manifold TopologicalSpace
open scoped ContDiff Topology
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.Analysis.Schauder

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [SecondCountableTopology M] [Nonempty M]

/-- The original open spatial domains give a countable relative cover of
`(cut,b] × M` by actual spacetime charts. Every patch retains the same terminal
time `b`, strict lower-time and spatial buffers, and a closed-cylinder relative
neighborhood at the covered point, including points at the terminal face. -/
theorem exists_countable_buffered_spacetime_cover_closed_top
    (U : ℕ → Opens M) (hcover : ∀ x : M, ∃ k, x ∈ U k)
    {cut b : ℝ} (hcb : cut < b) :
    ∃ (k : ℕ → ℕ) (p : ∀ i, U (k i)) (a₀ a a₁ r R Rext : ℕ → ℝ),
      (∀ i, cut < a₀ i ∧ a₀ i < a i ∧ a i < a₁ i ∧ a₁ i < b) ∧
      (∀ i, 0 < r i ∧ r i < R i ∧ R i < Rext i ∧ Rext i ≤ 1) ∧
      (∀ i, closedBall (toEuclidean (extChartAt I (p i) (p i))) (Rext i) ⊆
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target) ∧
      ∀ z ∈ Ioc cut b ×ˢ (univ : Set M), ∃ i,
        z ∈ (openDomainSpacetimeChart I (U (k i)) (p i)).source ∧
        openDomainSpacetimeChart I (U (k i)) (p i) z ∈
          Ioc (a₁ i) b ×ˢ
            ball (toEuclidean (extChartAt I (p i) (p i))) (r i) ∧
        ((openDomainSpacetimeChart I (U (k i)) (p i)).source ∩
          (openDomainSpacetimeChart I (U (k i)) (p i)) ⁻¹'
            (Icc (a₁ i) b ×ˢ
              ball (toEuclidean (extChartAt I (p i) (p i))) (r i))) ∈
          𝓝[Ioc cut b ×ˢ (univ : Set M)] z := by
  classical
  let S : Set (ℝ × M) := Ioc cut b ×ˢ univ
  have : Nonempty S := ⟨⟨(b, Classical.choice inferInstance),
    ⟨⟨hcb, le_rfl⟩, mem_univ _⟩⟩⟩
  choose k hk using fun z : S => hcover z.val.2
  let p : ∀ z : S, U (k z) := fun z => ⟨z.val.2, hk z⟩
  let center := fun z : S => toEuclidean (extChartAt I (p z) (p z))
  let chart := fun z : S => openDomainSpacetimeChart I (U (k z)) (p z)
  have htarget (z : S) : center z ∈ (euclideanChart I (p z)).target := by
    change (toEuclidean (E := E)).symm (toEuclidean (extChartAt I (p z) (p z))) ∈
      (extChartAt I (p z)).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target (p z)
  have hlocal (z : S) : ∃ ε : ℝ, 0 < ε ∧ ball (center z) ε ⊆
      (euclideanChart I (p z)).target :=
    Metric.isOpen_iff.mp (euclideanChart I (p z)).open_target _ (htarget z)
  choose ε hε hball using hlocal
  let Rext := fun z : S => min (ε z / 2) 1
  have hRext (z : S) : 0 < Rext z := lt_min (by linarith [hε z]) zero_lt_one
  have hRε (z : S) : Rext z < ε z := (min_le_left _ _).trans_lt (by linarith [hε z])
  let a₀ := fun z : S => cut + (z.val.1 - cut) / 4
  let a := fun z : S => cut + (z.val.1 - cut) / 2
  let a₁ := fun z : S => cut + 3 * (z.val.1 - cut) / 4
  let r := fun z : S => Rext z / 4
  let R := fun z : S => Rext z / 2
  let V := fun z : S => (chart z).source ∩
    chart z ⁻¹' (Ioi (a₁ z) ×ˢ ball (center z) (r z))
  have hVopen (z : S) : IsOpen (V z) :=
    (chart z).continuousOn.isOpen_inter_preimage (chart z).open_source
      (isOpen_Ioi.prod isOpen_ball)
  have hself (z : S) : z.val ∈ V z := by
    have ht := z.property.1
    have hr : 0 < r z := by dsimp [r]; linarith [hRext z]
    refine ⟨?_, ?_⟩
    · change z.val.1 ∈ (univ : Set ℝ) ∧
        z.val.2 ∈ (openDomainEuclideanChart I (U (k z)) (p z)).source
      exact ⟨mem_univ _, (mem_openDomainEuclideanChart_source _ (p z) (p z)).mpr
        (mem_extChartAt_source (p z))⟩
    · change openDomainSpacetimeChart I (U (k z)) (p z) (z.val.1, (p z).val) ∈
        Ioi (a₁ z) ×ˢ ball (center z) (r z)
      rw [openDomainSpacetimeChart_apply_coe]
      refine ⟨?_, mem_ball_self hr⟩
      change a₁ z < z.val.1
      dsimp [a₁]
      linarith [ht.1]
  obtain ⟨q, hq⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    V hVopen (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hself ⟨z, hz⟩⟩)
  refine ⟨fun i => k (q i), fun i => p (q i), fun i => a₀ (q i), fun i => a (q i),
    fun i => a₁ (q i), fun i => r (q i), fun i => R (q i),
    fun i => Rext (q i), ?_, ?_, ?_, ?_⟩
  · intro i
    have ht := (q i).property.1
    dsimp [a₀, a, a₁]
    exact ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.1],
      by linarith [ht.1, ht.2]⟩
  · intro i
    dsimp only [r, R]
    exact ⟨by linarith [hRext (q i)], by linarith [hRext (q i)],
      by linarith [hRext (q i)], min_le_right _ _⟩
  · intro i x hx
    exact hball (q i) (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (hRε (q i))))
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hq hz)
    refine ⟨i, hi.1, ⟨⟨hi.2.1, ?_⟩, hi.2.2⟩, ?_⟩
    · change z.1 ≤ b
      exact hz.1.2
    · apply mem_nhdsWithin.mpr
      refine ⟨V (q i), hVopen (q i), hi, ?_⟩
      intro w hw
      refine ⟨hw.1.1, ⟨hw.1.2.1.le, ?_⟩, hw.1.2.2⟩
      change w.1 ≤ b
      exact hw.2.1.2

end RicciFlow.Geometry.Manifold
