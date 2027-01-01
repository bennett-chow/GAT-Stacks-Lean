/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMaximum

/-! # Transporting a maximum through one inverse branch -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Geometric data on the particular disc. The normalized frame,
the log determinant, the barrier and the reference ratio all
refer to its own center. No maximum inequality is part of this data. -/
def nativeDiscChartData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f u : ℝ → E → ℝ) (x v : E) (t C L d : ℝ) : Prop :=
  ∃ (U : Set E) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (D : ℝ → ℂ → ℝ) (G : ℂ → E →L[ℝ] E →L[ℝ] ℝ) (du : ℝ),
    IsOpen U ∧ ContDiffOn ℝ 2 (f t) U ∧ ContDiffAt ℝ 2 (u t) x ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U) ∧
    ContinuousOn G (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ a b, G z a b = G z b a) ∧
      (∀ a, a ≠ 0 → 0 < G z a a) ∧ ∀ w, G z w w = nativeDiscLevi (f t) (x + z • v) w) ∧
    let H := fun z => Matrix.of (fun i j => G z (e i) (e j))
    H 0 = 1 ∧
    nativeDiscEvolution (fun s z => f s (x + z • v)) D t (fun z => Real.log (H z).det) ∧
    HasDerivAt (fun s => u s x) du t ∧
    let P := du - ∑ i, nativeDiscLevi (u t) x (e i)
    0 ≤ P ∧ nativeDiscLevi (u t) x v ≤ G 0 v v ∧
    ∃ (h : E →L[ℝ] E →L[ℝ] ℝ) (N R : ℝ),
      (∀ a b, h a b = h b a) ∧ (∀ a, a ≠ 0 → 0 < h a a) ∧
      (∑ i, h (e i) (e i)) ≤ L * P ∧ 0 ≤ N ∧
      1 ≤ N * (Matrix.of (fun i j => h (e i) (e j))).det ∧
      (∀ w, h w w ≤ R * ‖w‖ ^ 2) ∧ N * R ≤ C * Real.exp (d * u t x)

/-- Spatial transport needs only a germ at the fixed time. The
time test keeps the center and vector fixed. -/
def nativeDiscTransferContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (V : ℝ → X → E → ℝ) (W : ℝ → E → E → ℝ) (u : ℝ → X → ℝ)
    (I : E → X) (x : X) (y v : E) (m : ℕ) (K A ε t : ℝ),
    ContinuousAt I y → I y = x →
    (∀ᶠ p : E × E in 𝓝 (y, v), V t (I p.1) p.2 = W t p.1 p.2) →
    (∀ s, V s x v = W s y v) →
    let Q := nativeDiscValue V u m K A ε
    let P := nativeDiscValue W (fun r z => u r (I z)) m K A ε
    IsLocalMax (Q t) (x, v) → IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t →
    P t (y, v) = Q t (x, v) ∧ IsLocalMax (P t) (y, v) ∧
      IsLocalMaxOn (fun s => P s (y, v)) (Iic t) t

/-- No global choice of a common inverse sheet is required. -/
theorem native_disc_transfer : nativeDiscTransferContract := by
  intro X E _ _ V W u I x y v m K A ε t hi hx hv hw Q P hs ht
  have he (s : ℝ) : P s (y, v) = Q s (x, v) := by
    simp only [P, Q, nativeDiscValue, nativeDiscLogWeight, hx, hw]
  refine ⟨he t, ?_, ?_⟩
  · have hj : Tendsto (fun p : E × E => (I p.1, p.2)) (𝓝 (y, v)) (𝓝 (x, v)) := by
      rw [← hx]
      exact (hi.comp (continuousAt_fst (p := (y, v)))).prodMk continuousAt_snd
    change ∀ᶠ p : E × E in 𝓝 (y, v), P t p ≤ P t (y, v)
    rw [he t]
    filter_upwards [hv, hj.eventually hs] with p h hp
    have heq : P t p = Q t (I p.1, p.2) := by
      simp only [P, Q, nativeDiscValue, nativeDiscLogWeight, h]
    exact heq.trans_le hp
  · simp_rw [he]
    exact ht

end DifferentialGeometry.PDE.RicciFlow
end
