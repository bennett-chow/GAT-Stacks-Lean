/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CrossingAtlas
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Regularized section norms and convergence of the adapted densities -/

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {V : Measure X} {g : X → ℝ} {f : ℕ → X → ℝ}

/-- The smooth densities on the compact resolution. On each unit
polydisk one divides out the regularized squared section norms. The
remaining coefficient can vary with the smoothing. Only its upper
bound and its positive pointwise limit matter. -/
def HasKltSmoothing (V : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  (∀ j, Measurable (f j)) ∧ Measurable g ∧
  ∃ (N d : ℕ) (φ : Fin N → (Fin d → ℂ) → X) (a m M : Fin N → Fin d → ℝ)
    (A : Fin N → ℝ) (δ : ℕ → ℝ), (∀ k, Measurable (φ k)) ∧
    V ≤ ∑ k, (polydiskArea (Fin d)).map (φ k) ∧
    (∀ k i, -1 < a k i) ∧ (∀ k i, 0 < m k i) ∧ (∀ k, 0 ≤ A k) ∧
    (∀ j, δ j ∈ Icc 0 1) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ k, ∀ᵐ z ∂polydiskArea (Fin d), ∃ (w : Fin d → ℝ) (u : ℕ → ℝ) (v : ℝ),
      (∀ i, w i ∈ Icc (m k i) (M k i)) ∧ (∀ j, u j ∈ Ioc 0 (A k)) ∧
      0 < v ∧ Tendsto u atTop (𝓝 v) ∧
      g (φ k z) = v * ∏ i, (w i * ‖z i‖ ^ 2) ^ a k i ∧
      ∀ j, f j (φ k z) = u j * ∏ i, (w i * ‖z i‖ ^ 2 + δ j) ^ a k i

/-- The zero factors are removed before using continuity of a negative
power. This also proves positivity of the nonsmoothed limit almost everywhere. -/
theorem HasKltSmoothing.convergence (data : HasKltSmoothing V f g) :
    ∀ᵐ x ∂V, 0 < g x ∧ Tendsto (fun j => f j x) atTop (𝓝 (g x)) := by
  obtain ⟨mf, mg, N, d, φ, a, m, M, A, δ, maps, cover, _, hm, _, _, lim, charts⟩ := data
  apply Eventually.filter_mono (ae_mono cover)
  refine ae_finsetSum_measure_iff.mpr fun k _ => ?_
  refine (ae_map_iff (p := fun x => 0 < g x ∧ Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (maps k).aemeasurable ((measurableSet_lt measurable_const mg).inter
      (measurableSet_tendsto_fun mf mg))).mpr ?_
  filter_upwards [charts k, ae_polydisk_area] with z h hz
  obtain ⟨w, u, v, bound, _, hv, hu, value, approx⟩ := h
  have pos (i) : 0 < w i * ‖z i‖ ^ 2 :=
    mul_pos ((hm k i).trans_le (bound i).1) (sq_pos_of_pos (hz i).1)
  simp only [value, approx]
  refine ⟨mul_pos hv (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (pos i) _),
    hu.mul (tendsto_finsetProd _ fun i _ => ?_)⟩
  have step : Tendsto (fun j => w i * ‖z i‖ ^ 2 + δ j) atTop (𝓝 (w i * ‖z i‖ ^ 2)) := by
    simpa using lim.const_add (w i * ‖z i‖ ^ 2)
  exact step.rpow_const (Or.inl (pos i).ne')

/-- A single integrable envelope independent of the smoothing index,
including for sections with positive order. -/
theorem HasKltSmoothing.envelope (data : HasKltSmoothing V f g) :
    ∃ p : ℝ, 1 < p ∧ ∃ G : X → ℝ, Integrable G V ∧ ∀ j, ∀ᵐ x ∂V, |f j x ^ p| ≤ G x := by
  obtain ⟨mf, _, N, d, φ, a, m, M, A, δ, maps, cover, ha, hm, hA, small, _, charts⟩ := data
  apply normal_crossing_domination maps cover mf (M := fun k i => M k i + 1) hm ha hA
  intro k
  filter_upwards [charts k, ae_polydisk_area] with z h hz
  obtain ⟨w, u, _, bound, hu, _, _, _, approx⟩ := h
  intro j
  have pos (i) : 0 < w i * ‖z i‖ ^ 2 + δ j :=
    add_pos_of_pos_of_nonneg
      (mul_pos ((hm k i).trans_le (bound i).1) (sq_pos_of_pos (hz i).1)) (small j).1
  have prod := Finset.prod_pos (s := Finset.univ) fun i _ =>
    Real.rpow_pos_of_pos (pos i) (a k i)
  rw [approx]
  exact ⟨_, fun i => Real.section_regularization (hm k i) (bound i).1 (bound i).2
    ⟨(hz i).1, (hz i).2.le⟩ (small j), (mul_pos (hu j).1 prod).le,
    mul_le_mul_of_nonneg_right (hu j).2 prod.le⟩

end MeasureTheory
