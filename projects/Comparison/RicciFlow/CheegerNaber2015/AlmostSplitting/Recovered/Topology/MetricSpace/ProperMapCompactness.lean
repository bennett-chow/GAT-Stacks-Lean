/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.LipschitzCompactness
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! One subsequence of proper-target maps converges on every bounded ball. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

/-- A common Lipschitz bound and a bound at one source basepoint give a
subsequence converging uniformly on all bounded balls when both metric spaces
are proper. The actual limit retains both bounds. -/
theorem exists_locally_uniform_subseq_of_lipschitzWith_proper_target
    {Z C : Type*} [MetricSpace Z] [ProperSpace Z] [MetricSpace C] [ProperSpace C]
    (p : Z) (q : C) {K : ℝ≥0} {B : ℝ} (f : ℕ → Z → C)
    (hf : ∀ i, LipschitzWith K (f i)) (hb : ∀ i, dist (f i p) q ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → C,
      LipschitzWith K v ∧ dist (v p) q ≤ B ∧
      ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ z ∈ closedBall p R, dist (f (φ i) z) (v z) < ε := by
  let X : ℕ → Type _ := fun m => closedBall p ((m : ℝ) + 1)
  let : ∀ m, CompactSpace (X m) := fun m =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall p ((m : ℝ) + 1))
  let F : ℕ → ∀ m, X m →ᵇ C := fun i m =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => f i x, (hf i).continuous.comp continuous_subtype_val⟩
  have hbound (i m : ℕ) (x : X m) : dist (f i x) q ≤ (K : ℝ) * ((m : ℝ) + 1) + B := by
    have hh := (hf i).dist_le_mul (x : Z) p
    have ht := dist_triangle (f i x) (f i p) q
    have hm := mul_le_mul_of_nonneg_left x.property K.coe_nonneg
    have hbi := hb i
    linarith
  have hc (m : ℕ) : IsCompact (closure (range fun i => F i m)) := by
    have heq : Equicontinuous ((↑) : range (fun i => F i m) → X m → C) := by
      apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K : ℝ) * r)
        (by simpa only [Pi.mul_apply, mul_zero] using!
          (continuous_const.mul continuous_id :
            Continuous (fun r : ℝ => (K : ℝ) * r)).tendsto 0)
      intro x y j
      obtain ⟨i, hi⟩ := j.property
      rw [← hi]
      exact (hf i).dist_le_mul x y
    exact BoundedContinuousFunction.arzela_ascoli
      (closedBall q ((K : ℝ) * ((m : ℝ) + 1) + B))
      (isCompact_closedBall q _) (range fun i => F i m)
      (fun h x hh => by obtain ⟨i, rfl⟩ := hh; exact hbound i m x) heq
  obtain ⟨g, _, φ, hφ, ht⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (fun i m => subset_closure (mem_range_self i))
  have hu (m : ℕ) : TendstoUniformly (fun i (x : X m) => f (φ i) x) (g m) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((tendsto_pi_nhds.mp ht) m)
  choose N hN using fun z : Z => exists_nat_gt (dist z p)
  have hball (z : Z) : z ∈ closedBall p ((N z : ℝ) + 1) := by
    change dist z p ≤ (N z : ℝ) + 1
    linarith [hN z]
  let v : Z → C := fun z => g (N z) ⟨z, hball z⟩
  have hvlim (z : Z) : Tendsto (fun i => f (φ i) z) atTop (𝓝 (v z)) :=
    (hu (N z)).tendsto_at ⟨z, hball z⟩
  have heq (m : ℕ) (x : X m) : g m x = v x :=
    tendsto_nhds_unique ((hu m).tendsto_at x) (hvlim x)
  refine ⟨φ, hφ, v, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hvlim x).dist (hvlim y))
      (Eventually.of_forall fun i => (hf (φ i)).dist_le_mul x y)
  · exact le_of_tendsto ((hvlim p).dist tendsto_const_nhds) (Eventually.of_forall fun i => hb (φ i))
  · intro R ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt R
    filter_upwards [Metric.tendstoUniformly_iff.mp (hu m) ε hε] with i hi
    intro z hz
    have hzm : z ∈ closedBall p ((m : ℝ) + 1) := by
      change dist z p ≤ (m : ℝ) + 1
      have hz' : dist z p ≤ R := hz
      linarith
    have hh := hi ⟨z, hzm⟩
    rw [heq m ⟨z, hzm⟩] at hh
    simpa only [dist_comm] using hh
