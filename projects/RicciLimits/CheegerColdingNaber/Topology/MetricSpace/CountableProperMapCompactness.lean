/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.LipschitzCompactness
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! One subsequence retains a countable family of proper-target maps on every bounded ball. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

/-- A countable family of original maps with a Lipschitz constant and based
bound for each family member has ONE subsequence converging locally uniformly
for every member. Constants may grow arbitrarily with the family index. -/
theorem exists_locally_uniform_subseq_of_countable_lipschitz_family
    {J Z C : Type*} [Countable J]
    [MetricSpace Z] [ProperSpace Z] [MetricSpace C] [ProperSpace C]
    (p : Z) (q : C) (K : J → ℝ≥0) (B : J → ℝ) (f : ℕ → J → Z → C)
    (hf : ∀ i j, LipschitzWith (K j) (f i j))
    (hb : ∀ i j, dist (f i j p) q ≤ B j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : J → Z → C,
      (∀ j, LipschitzWith (K j) (v j)) ∧ (∀ j, dist (v j p) q ≤ B j) ∧
      ∀ j, ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ z ∈ closedBall p R, dist (f (φ i) j z) (v j z) < ε := by
  let X : J × ℕ → Type _ := fun a => closedBall p ((a.2 : ℝ) + 1)
  let : ∀ a, CompactSpace (X a) := fun a =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall p ((a.2 : ℝ) + 1))
  let F : ℕ → ∀ a, X a →ᵇ C := fun i a =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => f i a.1 x, (hf i a.1).continuous.comp continuous_subtype_val⟩
  have hbound (i : ℕ) (a : J × ℕ) (x : X a) :
      dist (f i a.1 x) q ≤ (K a.1 : ℝ) * ((a.2 : ℝ) + 1) + B a.1 := by
    have hh := (hf i a.1).dist_le_mul (x : Z) p
    have ht := dist_triangle (f i a.1 x) (f i a.1 p) q
    have hm := mul_le_mul_of_nonneg_left x.property (K a.1).coe_nonneg
    have hbi := hb i a.1
    linarith
  have hc (a : J × ℕ) : IsCompact (closure (range fun i => F i a)) := by
    have heq : Equicontinuous ((↑) : range (fun i => F i a) → X a → C) := by
      apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K a.1 : ℝ) * r)
        (by simpa only [Pi.mul_apply, mul_zero] using!
          (continuous_const.mul continuous_id :
            Continuous (fun r : ℝ => (K a.1 : ℝ) * r)).tendsto 0)
      intro x y j
      obtain ⟨i, hi⟩ := j.property
      rw [← hi]
      exact (hf i a.1).dist_le_mul x y
    exact BoundedContinuousFunction.arzela_ascoli
      (closedBall q ((K a.1 : ℝ) * ((a.2 : ℝ) + 1) + B a.1))
      (isCompact_closedBall q _) (range fun i => F i a)
      (fun h x hh => by obtain ⟨i, rfl⟩ := hh; exact hbound i a x) heq
  obtain ⟨g, _, φ, hφ, ht⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (fun i m => subset_closure (mem_range_self i))
  have hu (j : J) (m : ℕ) :
      TendstoUniformly (fun i (x : X (j, m)) => f (φ i) j x) (g (j, m)) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((tendsto_pi_nhds.mp ht) (j, m))
  choose N hN using fun z : Z => exists_nat_gt (dist z p)
  have hball (z : Z) : z ∈ closedBall p ((N z : ℝ) + 1) := by
    change dist z p ≤ (N z : ℝ) + 1
    linarith [hN z]
  let v : J → Z → C := fun j z => g (j, N z) ⟨z, hball z⟩
  have hvlim (j : J) (z : Z) : Tendsto (fun i => f (φ i) j z) atTop (𝓝 (v j z)) :=
    (hu j (N z)).tendsto_at ⟨z, hball z⟩
  have heq (j : J) (m : ℕ) (x : X (j, m)) : g (j, m) x = v j x :=
    tendsto_nhds_unique ((hu j m).tendsto_at x) (hvlim j x)
  refine ⟨φ, hφ, v, ?_, ?_, ?_⟩
  · intro j
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hvlim j x).dist (hvlim j y))
      (Eventually.of_forall fun i => (hf (φ i) j).dist_le_mul x y)
  · intro j
    exact le_of_tendsto ((hvlim j p).dist tendsto_const_nhds)
      (Eventually.of_forall fun i => hb (φ i) j)
  · intro j R ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt R
    filter_upwards [Metric.tendstoUniformly_iff.mp (hu j m) ε hε] with i hi
    intro z hz
    have hzm : z ∈ closedBall p ((m : ℝ) + 1) := by
      change dist z p ≤ (m : ℝ) + 1
      have hz' : dist z p ≤ R := hz
      linarith
    have hh := hi ⟨z, hzm⟩
    rw [heq j m ⟨z, hzm⟩] at hh
    simpa only [dist_comm] using hh
