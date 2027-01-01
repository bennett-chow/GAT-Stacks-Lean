/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFiberTube
import OriginalRapidIdealSources

/-! # Freeze target coordinates on the original graph -/
noncomputable section
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open Filter Set

/-- Local joint coordinates on the graph. S describes the graph, T
indexes the ambient target coordinates, and w gives their fixed values.
Every sufficiently close graph zero lies in the larger chart V. -/
def nativeMarkedGraphCharts {R Y : Type*} [MetricSpace R] [MetricSpace Y]
    (f : R → Y) (y : Y) : Prop :=
  ∀ a, f a = y → ∃ (m : ℕ) (φ : R → Fin m → ℂ) (U V : Set R)
    (S : Set (MvPolynomial (Fin m) ℂ)) (T : Set (Fin m)) (w : Fin m → ℂ)
    (B C H δ : ℝ), U ∈ 𝓝 a ∧ 0 ≤ C ∧ 0 ≤ H ∧ 0 < δ ∧
    (∀ b ∈ V, (∀ i ∈ T, φ b i = w i) → f b = y) ∧
    ∀ v ∈ U, ‖φ v‖ ≤ B ∧ (∀ P ∈ S, MvPolynomial.eval (φ v) P = 0) ∧
      (∀ i ∈ T, dist (φ v i) (w i) ≤ C * dist (f v) y) ∧
      (∀ z, dist z (φ v) ≤ δ → (∀ P ∈ S, MvPolynomial.eval z P = 0) →
        ∃ b ∈ V, φ b = z) ∧
      ∀ b ∈ V, dist v b ≤ H * dist (φ b) (φ v)

/-- The tube conclusion used for scalar sampling, with the neighborhood
fixed before the small radius. No regularity on the target is required. -/
def nativeMarkingTubeContract : Prop :=
  ∀ {R Y : Type*} [MetricSpace R] [CompactSpace R] [MetricSpace Y]
    (f : R → Y) (y : Y) (L : ℝ≥0) (N : Set R), Continuous f →
    nativeMarkedGraphCharts f y → (∀ a, f a = y → N ∈ 𝓝 a) →
    ∃ (k : ℕ) (H : ℝ), 0 < k ∧ 0 ≤ H ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v, dist (f v) y ≤ L * r ^ k →
        v ∈ N ∧ ∃ b : {a | f a = y}, dist v b.val ≤ H * r ^ 2

/-- Adjoin linear equations only in the target slots. The full graph
relations remain in the system during the simultaneous repair. -/
theorem native_marking_tube : nativeMarkingTubeContract := by
  intro R Y _ _ _ f y L N hf charts hN
  apply native_fiber_tube f y L N hf hN
  intro a ha
  obtain ⟨m, φ, U, V, S, T, w, B, C, H, δ, hu, hC, hH, hδ, htarget, hgraph⟩ :=
    charts a ha
  let E := fun i : Fin m => MvPolynomial.X i - MvPolynomial.C (w i)
  let equations := S ∪ E '' T
  obtain ⟨n, _, hrepair⟩ := native_polynomial_repair equations B
  have he (v : Fin m → ℂ) (i : Fin m) :
      MvPolynomial.eval v (E i) = v i - w i := by
    simp only [E, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.pow 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact pow_pos (show 0 < r from hr) 2
  have hc : Tendsto (fun r : ℝ => C * L * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (C * L)
  refine ⟨U, hu, 2 * n + 1, H, Nat.succ_pos _, hH, ?_⟩
  filter_upwards [hsq.eventually hrepair,
    (tendsto_nhds_of_tendsto_nhdsWithin hsq).eventually (gt_mem_nhds hδ),
    hc.eventually (gt_mem_nhds zero_lt_one)] with r hr hrδ hrC
  intro v hv hnear
  obtain ⟨hB, hs, hcoord, hinv, hmetric⟩ := hgraph v hv
  have hres (P) (hp : P ∈ equations) :
      ‖MvPolynomial.eval (φ v) P‖ ≤ (r ^ 2) ^ n := by
    rcases hp with hp | ⟨i, hi, rfl⟩
    · rw [hs P hp, norm_zero]
      exact pow_nonneg (sq_nonneg _) _
    rw [he, ← dist_eq_norm]
    refine (hcoord i hi).trans ((mul_le_mul_of_nonneg_left hnear hC).trans ?_)
    calc
      C * (L * r ^ (2 * n + 1)) = (C * L * r) * (r ^ 2) ^ n := by
        rw [pow_succ, pow_mul]
        ring
      _ ≤ (r ^ 2) ^ n := mul_le_of_le_one_left (pow_nonneg (sq_nonneg _) _) (le_of_lt hrC)
  obtain ⟨z, hz, hzero⟩ := hr (φ v) hB hres
  obtain ⟨b, hb, heq⟩ := hinv z (hz.trans (le_of_lt hrδ)) (fun P h => hzero P (Or.inl h))
  refine ⟨b, htarget b hb ?_, (hmetric b hb).trans (mul_le_mul_of_nonneg_left ?_ hH)⟩
  · intro i hi
    rw [heq, ← sub_eq_zero, ← he]
    exact hzero _ (Or.inr (mem_image_of_mem E hi))
  · rwa [heq]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_marking_tube))

end DifferentialGeometry.PDE.RicciFlow
end
