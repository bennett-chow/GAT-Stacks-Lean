/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffMaximum

/-! # Coercivity of the fixed chart trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The fixed basis need not be orthonormal in the moving metric.
Keep the exact coordinate length of the first argument of Γ. -/
def nativeCoerciveTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    ∀ z ∈ U, ∀ {m : ℕ} (b e : Module.Basis (Fin m) ℝ E) (L : E → ℝ),
    Matrix.of (fun i j => G z (e i) (e j)) = 1 →
    let Γ := nativeKahlerGamma G z
    (∀ v, nativeMetricTrace e z (fun p => G p v v) =
      nativeKahlerForcing L v v z - 2 * ∑ j, G z (Γ v (e j)) (Γ v (e j))) →
    let T := fun p => ∑ i, G p (b i) (b i)
    let Q := ∑ i, ∑ j, G z (Γ (b i) (e j)) (Γ (b i) (e j))
    ContDiffAt ℝ ∞ T z ∧ 0 ≤ Q ∧
    nativeMetricTrace e z T = (∑ i, nativeKahlerForcing L (b i) (b i) z) - 2 * Q ∧
    ∀ a d v : E, G z a a = 1 → G z d d = 1 →
      (G z (Γ v d) a) ^ 2 ≤ (∑ i, (b.repr v i) ^ 2) * Q

open private trace_add from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
local notation "Frame" => Module.Basis (Fin m) ℝ E
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem fixed_basis_bound (b : Frame) (l : E →L[ℝ] ℝ) (v : E) :
    (l v) ^ 2 ≤ (∑ i, (b.repr v i) ^ 2) * ∑ i, (l (b i)) ^ 2 := by
  have hv := congrArg l (b.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  rw [← hv]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem normalized_expansion (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (l : E →L[ℝ] ℝ) (v : E) :
    ∑ i, g (e i) v * l (e i) = l v := by
  have hv := congrArg l (native_frame_resolve g e he v)
  simpa only [map_sum, map_smul, smul_eq_mul] using hv

private theorem normalized_square (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (v : E) :
    ∑ i, (g (e i) v) ^ 2 = g v v := by
  simpa only [sq, ContinuousLinearMap.flip_apply] using
    normalized_expansion g e he (g.flip v) v

private theorem normalized_bound (g : B) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (l : E →L[ℝ] ℝ) (v : E) :
    (l v) ^ 2 ≤ g v v * ∑ i, (l (e i)) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => g (e i) v)
    (fun i => l (e i))
  rw [normalized_expansion g e he l v, normalized_square g e he v] at h
  exact h

private theorem component_control (g : B) (b e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (Γ : E → E →L[ℝ] E)
    (hs : ∀ u w, Γ u w = Γ w u) (a d v : E) (ha : g a a = 1) (hd : g d d = 1) :
    (g (Γ v d) a) ^ 2 ≤ (∑ i, (b.repr v i) ^ 2) *
      ∑ i, ∑ j, g (Γ (b i) (e j)) (Γ (b i) (e j)) := by
  rw [hs v d]
  refine (fixed_basis_bound b ((g.flip a).comp (Γ d)) v).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  change (g (Γ d (b i)) a) ^ 2 ≤ _
  rw [hs d]
  have h := normalized_bound g e he ((g.flip a).comp (Γ (b i))) d
  rw [hd, one_mul] at h
  refine h.trans (Finset.sum_le_sum fun j _ => ?_)
  have h₁ := normalized_bound g e he (g.flip a) (Γ (b i) (e j))
  simp only [ContinuousLinearMap.flip_apply, normalized_square g e he a,
    ha, mul_one] at h₁
  exact h₁

private theorem fixed_trace_sum (e : Frame) (z : E) (f : Fin m → E → ℝ)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) z) (s : Finset (Fin m)) :
    ContDiffAt ℝ ∞ (fun p => ∑ i ∈ s, f i p) z ∧
    nativeMetricTrace e z (fun p => ∑ i ∈ s, f i p) =
      ∑ i ∈ s, nativeMetricTrace e z (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const, by simp [nativeMetricTrace]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hf i).add ih.1, (trace_add e z (hf i) ih.1).trans (congrArg _ ih.2)⟩

/-- Sum the stationary diagonal equations in the fixed basis,
and apply the two frame estimates to the same connection. -/
theorem native_coercive_trace : nativeCoerciveTraceContract := by
  intro E _ _ _ U G h z hz m b e L he Γ heq T Q
  obtain ⟨_, _, hs, _⟩ := native_kahler_connection E U G h z hz
  have hf (i : Fin m) : ContDiffAt ℝ ∞ (fun p => G p (b i) (b i)) z :=
    h.1.2.1 z hz (b i) (b i)
  obtain ⟨ht, hsum⟩ := fixed_trace_sum e z (fun i p => G p (b i) (b i)) hf Finset.univ
  refine ⟨ht, ?_, ?_, component_control (G z) b e he Γ hs⟩
  · have hnn (x : E) : 0 ≤ G z x x := by
      rw [← normalized_square (G z) e he x]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
  · unfold T Q
    rw [hsum]
    simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]

end DifferentialGeometry.PDE.RicciFlow
end
