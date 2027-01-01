/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Topology.MetricSpace.LengthSpaceRiemannian

/-! # Transport of points along short Riemannian paths

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1): the path-lifting step behind the near same-time preimages of
the local maps of an atlas (`LimitRowGlueNearPreimageStatement`).

* `exists_rel_le_mul_eLength_of_path_emetric`: the transport lemma
  `RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path` for a pseudo-extended-metric target
  (a Riemannian manifold need not be connected, so its length distance may be infinite).
* `exists_rel_le_mul_of_riemannianEDistOf_lt`: the same along a path of length `< r` joining
  two points at `g`-distance `< r` of a Riemannian manifold, with the local cost measured by the
  `g`-distance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure

/-- **Transport of a path along a locally Lipschitz relation, extended-metric target.** As
`RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path`, for a pseudo-extended-metric space `Y`:
a Lebesgue number of the cover of the compact `S` and uniform continuity cut `γ` into short
steps, and induction along the steps keeps the related points in `A`. -/
theorem exists_rel_le_mul_eLength_of_path_emetric {X Y : Type*} [PseudoEMetricSpace Y]
    (D : X → X → ℝ≥0∞) (hD : ∀ a b c, D a c ≤ D a b + D b c) (R : X → Y → Prop)
    {A : Set X} {S : Set Y} (hS : IsCompact S) (hAS : ∀ a ∈ A, ∀ w, R a w → w ∈ S)
    {L : ℝ≥0∞}
    (hloc : ∀ w ∈ S, ∃ N : Set Y, IsOpen N ∧ w ∈ N ∧ ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ a₁, R a₁ w₁ →
      ∃ a₂, R a₂ w₂ ∧ D a₁ a₂ ≤ L * edist w₁ w₂)
    {a₀ : X} {ρ : ℝ≥0∞} (hA : ∀ a, D a₀ a < ρ → a ∈ A) (hD₀ : D a₀ a₀ = 0)
    {z₁ z₂ : Y} (h₀ : R a₀ z₁) (γ : Path z₁ z₂) (hγ : L * γ.eLength < ρ) :
    ∃ b, R b z₂ ∧ D a₀ b ≤ L * γ.eLength := by
  choose! N hNo hwN hN using hloc
  obtain ⟨δ, hδ, hleb⟩ := uniformity_basis_edist.lebesgue_number_lemma hS
    (U := fun w : S => N w) (fun w => hNo w w.2) fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hwN w hw⟩
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    γ.continuous_extend.continuousOn
  obtain ⟨η, hη, hηδ⟩ := (Metric.uniformity_basis_dist.uniformContinuousOn_iff
    uniformity_basis_edist).1 huc δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  set u : ℕ → ℝ := fun k => min (k / K) 1 with hu
  have hmono : Monotone u := fun a b hab => min_le_min_right _
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hKpos.le)
  have hu0 : u 0 = 0 := by simp [hu]
  have huK : u K = 1 := by simp [hu, div_self hKpos.ne']
  have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hstep : ∀ k, edist (γ.extend (u k)) (γ.extend (u (k + 1))) < δ := by
    intro k
    refine hηδ _ (huI k) _ (huI (k + 1)) ?_
    change dist (u k) (u (k + 1)) < η
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k)))]
    have h3 : 1 / (K : ℝ) < η := by
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hη] at hK
      linarith
    exact (RicciFlow.Geometry.uniformPartition_step hKpos k).trans_lt h3
  set Sk : ℕ → ℝ≥0∞ := fun k =>
    ∑ j ∈ Finset.range k, edist (γ.extend (u (j + 1))) (γ.extend (u j)) with hSk
  have hSle : ∀ k, Sk k ≤ γ.eLength := fun k => eVariationOn.sum_le hmono huI
  have key : ∀ k, ∃ a, R a (γ.extend (u k)) ∧ D a₀ a ≤ L * Sk k := by
    intro k
    induction k with
    | zero =>
      refine ⟨a₀, by rwa [hu0, γ.extend_zero], ?_⟩
      rw [hD₀]
      exact bot_le
    | succ k ih =>
      obtain ⟨a, ha, hDa⟩ := ih
      have haA : a ∈ A := hA a (hDa.trans_lt ((mul_le_mul_right (hSle k) L).trans_lt hγ))
      have hwS : γ.extend (u k) ∈ S := hAS a haA _ ha
      obtain ⟨w, hw⟩ := hleb _ hwS
      have h1 : γ.extend (u k) ∈ N w := hw (by
        change edist (γ.extend (u k)) (γ.extend (u k)) < δ
        rw [edist_self]
        exact hδ)
      have h2 : γ.extend (u (k + 1)) ∈ N w := hw (by
        change edist (γ.extend (u k)) (γ.extend (u (k + 1))) < δ
        exact hstep k)
      obtain ⟨a', ha', hDa'⟩ := hN w w.2 _ h1 _ h2 a ha
      refine ⟨a', ha', ?_⟩
      calc D a₀ a' ≤ D a₀ a + D a a' := hD a₀ a a'
        _ ≤ L * Sk k + L * edist (γ.extend (u (k + 1))) (γ.extend (u k)) := by
            rw [edist_comm]
            exact add_le_add hDa hDa'
        _ = L * Sk (k + 1) := by
            rw [← mul_add]
            congr 1
            exact (Finset.sum_range_succ _ k).symm
  obtain ⟨b, hb, hDb⟩ := key K
  rw [huK, γ.extend_one] at hb
  exact ⟨b, hb, hDb.trans (mul_le_mul_right (hSle K) L)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Transport along a short Riemannian path.** Let `R` relate points of `X` (with a function
`D` satisfying the triangle inequality) to points of a Riemannian manifold `(M, g)`. Suppose
every point of a compact `S ⊆ M` has an open neighbourhood `N` such that a point related to
`w₁ ∈ N` can be moved to a point related to `w₂ ∈ N` at `D`-cost `≤ L · d_g(w₁, w₂)`, and points
related to points of `A` lie in `S`. If `a₀` is related to `z₁`, every `a` with `D(a₀, a) < ρ`
lies in `A`, `d_g(z₁, z₂) < r` and `L r < ρ`, then some `b` related to `z₂` has
`D(a₀, b) ≤ L r`. A path of length `< r` (`IsRiemannianManifold.isLengthSpace`) for the length
distance of `g` and `exists_rel_le_mul_eLength_of_path_emetric`. -/
theorem exists_rel_le_mul_of_riemannianEDistOf_lt {X M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [RegularSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (D : X → X → ℝ≥0∞) (hD : ∀ a b c, D a c ≤ D a b + D b c) (R : X → M → Prop)
    {A : Set X} {S : Set M} (hS : IsCompact S) (hAS : ∀ a ∈ A, ∀ w, R a w → w ∈ S)
    {L : ℝ≥0∞}
    (hloc : ∀ w ∈ S, ∃ N : Set M, IsOpen N ∧ w ∈ N ∧ ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ a₁, R a₁ w₁ →
      ∃ a₂, R a₂ w₂ ∧ D a₁ a₂ ≤ L * riemannianEDistOf (I := 𝓘(ℝ, E)) g w₁ w₂)
    {a₀ : X} {ρ : ℝ≥0∞} (hA : ∀ a, D a₀ a < ρ → a ∈ A) (hD₀ : D a₀ a₀ = 0)
    {z₁ z₂ : M} (h₀ : R a₀ z₁) {r : ℝ≥0∞}
    (hz : riemannianEDistOf (I := 𝓘(ℝ, E)) g z₁ z₂ < r) (hLr : L * r < ρ) :
    ∃ b, R b z₂ ∧ D a₀ b ≤ L * r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have _ : IsRiemannianManifold 𝓘(ℝ, E) M := ⟨fun _ _ => rfl⟩
  change edist z₁ z₂ < r at hz
  obtain ⟨γ, hlen⟩ := (IsRiemannianManifold.isLengthSpace 𝓘(ℝ, E)).exists_eLength_lt hz
  have hLγ : L * γ.eLength ≤ L * r := mul_le_mul_right hlen.le L
  obtain ⟨b, hb, hDb⟩ := exists_rel_le_mul_eLength_of_path_emetric D hD R hS hAS hloc hA hD₀
    h₀ γ (hLγ.trans_lt hLr)
  exact ⟨b, hb, hDb.trans hLγ⟩

end RicciFlow.Bamler.Structure
