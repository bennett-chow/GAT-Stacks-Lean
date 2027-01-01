/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffPartition

/-!
# Geometric query bounds for active nested partition pieces

Actual covering supports, the weighted scale, and the plateau at covering
centers give the local center/radius windows used in projection interpolation.
The bounds hold on closed supports, including derivative boundary points.
-/
open Set Metric
noncomputable section
variable {E : Type*} [PseudoMetricSpace E]

/-- Every active nonbackground piece supplies an admissible center query
inside a fixed comparison window at the actual smoothed scale. -/
theorem nestedCutoffPiece_query_bounds
    {s : ℕ → Finset E} {φ : ℕ → E → E → ℝ} {S : ℕ → E → ℝ}
    (hφn : ∀ β, ∀ a ∈ s β, ∀ x, 0 ≤ φ β a x)
    (hsum : ∀ β x, (∑ a ∈ s β, φ β a x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ β, Continuous (S β))
    (hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[nhds x] (fun _ => 1))
    {T : ℝ} (hT : 0 < T)
    (hsupport : ∀ β, ∀ a ∈ s β, tsupport (φ β a) ⊆
      closedBall a (4 * (T * (1 / 1000 : ℝ) ^ β / 1000)))
    (hcore : ∀ β, ∀ a ∈ s β, S β a = 1)
    (n : ℕ) (β : Fin (n + 1)) {a x : E} (ha : a ∈ s β)
    (hx : x ∈ tsupport (nestedCutoffPiece φ S n β a)) :
    let σ : E → ℝ := nestedCutoffScale (fun i => 1000 * (T * (1 / 1000 : ℝ) ^ i)) S n
    let t := T * (1 / 1000 : ℝ) ^ (β : ℕ)
    0 < σ x ∧ σ a ≤ t ∧ dist x a ≤ 4 * σ x ∧ σ x / 10000 < t ∧ t < 10000 * σ x := by
  dsimp only
  let c : ℕ → ℝ := fun i => 1000 * (T * (1 / 1000 : ℝ) ^ i)
  have hcpos (i : ℕ) : 0 < c i := by dsimp [c]; positivity
  have hcstep (i : ℕ) : c (i + 1) = (1 / 1000 : ℝ) * c i := by
    dsimp [c]
    rw [pow_succ]
    ring
  have hc : Antitone c := by
    apply antitone_nat_of_succ_le
    intro i
    rw [hcstep]
    linarith [hcpos i]
  have hnext : c ((β : ℕ) + 1) = T * (1 / 1000 : ℝ) ^ (β : ℕ) := by
    rw [hcstep]
    dsimp [c]
    ring
  have hp (i : ℕ) (y : E) (hy : 0 < S (i + 1) y) : S i y = 1 :=
    (hnest i y (subset_tsupport _ hy.ne')).eq_of_nhds
  have hlevel := tsupport_nestedCutoffPiece_subset hφn hsum hS hp n β ha hx
  have hbounds := nestedCutoffScale_mem_Icc_on_tsupport hcont hS hnest hc
    (q := 1 / 1000) (by norm_num) hcstep n β.succ hlevel
  change nestedCutoffScale c S n x ∈
    Icc ((1 / 1000 : ℝ) * c ((β : ℕ) + 1)) (c ((β : ℕ) + 1) / (1 / 1000)) at hbounds
  rw [hnext] at hbounds
  have ht : 0 < T * (1 / 1000 : ℝ) ^ (β : ℕ) := by positivity
  have hσpos : 0 < nestedCutoffScale c S n x := by linarith [hbounds.1]
  have hadmissible := nestedCutoffScale_le_of_cutoff_eq_one hc (fun i => hS i a)
    (antitone_of_nested_cutoffs hS hnest a) (n := n) (by omega : (β : ℕ) ≤ n) (hcore β a ha)
  rw [hnext] at hadmissible
  have hdist : dist x a ≤ 4 * (T * (1 / 1000 : ℝ) ^ (β : ℕ) / 1000) :=
    hsupport β a ha (tsupport_nestedCutoffPiece_subset_original φ S n β a hx)
  refine ⟨hσpos, hadmissible, ?_, ?_, ?_⟩
  · linarith [hbounds.1]
  · linarith [hbounds.2]
  · linarith [hbounds.1]
