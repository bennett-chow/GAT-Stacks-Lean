/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SpacetimeCharts
import Mathlib.Topology.Compactness.Lindelof

/-! # A countable buffered spacetime cover subordinate to the original open domains -/
set_option autoImplicit false
noncomputable section
open Set Metric Manifold TopologicalSpace
open scoped ContDiff Topology
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.Analysis.Schauder
/-- An interior coordinate cylinder gives a neighborhood contained in the
corresponding closed-time cylinder; this retains the original relative cover. -/
theorem closed_cylinder_preimage_mem_nhds
    {X V : Type*} [TopologicalSpace X] [PseudoMetricSpace V]
    (chart : OpenPartialHomeomorph X (ℝ × V)) {z : X} {a b r : ℝ} {x₀ : V}
    (hz : z ∈ chart.source) (hc : chart z ∈ Ioo a b ×ˢ ball x₀ r) :
    chart.source ∩ chart ⁻¹' (Icc a b ×ˢ ball x₀ r) ∈ 𝓝 z := by
  apply Filter.mem_of_superset
    ((chart.continuousOn.isOpen_inter_preimage chart.open_source
      (isOpen_Ioo.prod isOpen_ball)).mem_nhds ⟨hz, hc⟩)
  intro y hy
  exact ⟨hy.1, Ioo_subset_Icc_self hy.2.1, hy.2.2⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [SecondCountableTopology M] [Nonempty M]

/-- An open exhaustion supplies a countable spacetime chart cover with two
strict spatial buffers and two strict bottom-time buffers. Every chart is the
actual chart on its chosen exhaustion domain, with time unchanged. -/
theorem exists_countable_buffered_spacetime_cover
    (U : ℕ → Opens M) (hcover : ∀ x : M, ∃ k, x ∈ U k)
    {T : ℝ} (hT : 0 < T) :
    ∃ (k : ℕ → ℕ) (p : ∀ i, U (k i)) (a₀ a a₁ b r R Rext : ℕ → ℝ),
      (∀ i, 0 < a₀ i ∧ a₀ i < a i ∧ a i < a₁ i ∧ a₁ i < b i ∧ b i < T) ∧
      (∀ i, 0 < r i ∧ r i < R i ∧ R i < Rext i ∧ Rext i ≤ 1) ∧
      (∀ i, closedBall (toEuclidean (extChartAt I (p i) (p i))) (Rext i) ⊆
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target) ∧
      ∀ z ∈ Ioo 0 T ×ˢ (univ : Set M), ∃ i,
        z ∈ (openDomainSpacetimeChart I (U (k i)) (p i)).source ∧
        openDomainSpacetimeChart I (U (k i)) (p i) z ∈
          Ioo (a₁ i) (b i) ×ˢ
            ball (toEuclidean (extChartAt I (p i) (p i))) (r i) := by
  classical
  let S : Set (ℝ × M) := Ioo 0 T ×ˢ univ
  have : Nonempty S := ⟨⟨(T / 2, Classical.choice inferInstance),
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩⟩⟩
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
  let a₀ := fun z : S => z.val.1 / 4
  let a := fun z : S => z.val.1 / 2
  let a₁ := fun z : S => 3 * z.val.1 / 4
  let b := fun z : S => (z.val.1 + T) / 2
  let r := fun z : S => Rext z / 4
  let R := fun z : S => Rext z / 2
  let V := fun z : S => (chart z).source ∩
    chart z ⁻¹' (Ioo (a₁ z) (b z) ×ˢ ball (center z) (r z))
  have hVopen (z : S) : IsOpen (V z) :=
    (chart z).continuousOn.isOpen_inter_preimage (chart z).open_source
      (isOpen_Ioo.prod isOpen_ball)
  have hself (z : S) : z.val ∈ V z := by
    have ht := z.property.1
    have hr : 0 < r z := by dsimp [r]; linarith [hRext z]
    refine ⟨?_, ?_⟩
    · change z.val.1 ∈ (univ : Set ℝ) ∧
        z.val.2 ∈ (openDomainEuclideanChart I (U (k z)) (p z)).source
      exact ⟨mem_univ _, (mem_openDomainEuclideanChart_source _ (p z) (p z)).mpr
        (mem_extChartAt_source (p z))⟩
    · change openDomainSpacetimeChart I (U (k z)) (p z) (z.val.1, (p z).val) ∈
        Ioo (a₁ z) (b z) ×ˢ ball (center z) (r z)
      rw [openDomainSpacetimeChart_apply_coe]
      exact ⟨⟨by dsimp [a₁]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩,
        mem_ball_self hr⟩
  obtain ⟨q, hq⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    V hVopen (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hself ⟨z, hz⟩⟩)
  refine ⟨fun i => k (q i), fun i => p (q i), fun i => a₀ (q i), fun i => a (q i),
    fun i => a₁ (q i), fun i => b (q i), fun i => r (q i), fun i => R (q i),
    fun i => Rext (q i), ?_, ?_, ?_, ?_⟩
  · intro i
    have ht := (q i).property.1
    dsimp [a₀, a, a₁, b]
    exact ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.1],
      by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  · intro i
    dsimp only [r, R]
    exact ⟨by linarith [hRext (q i)], by linarith [hRext (q i)],
      by linarith [hRext (q i)], min_le_right _ _⟩
  · intro i x hx
    exact hball (q i) (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (hRε (q i))))
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hq hz)
    exact ⟨i, hi⟩

end RicciFlow.Geometry.Manifold
