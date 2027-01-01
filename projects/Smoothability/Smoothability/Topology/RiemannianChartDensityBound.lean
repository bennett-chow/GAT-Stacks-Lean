/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! # Two-sided bounds for the actual volume density on a compact chart set -/
public section
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff
namespace Smoothability
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun x : M => TangentSpace I x)]

/-- The SAME metric density has a positive uniform lower bound and a finite
upper bound on every compact subset of a genuine chart, including the empty set. -/
theorem exists_compact_chartVolumeDensity_bounds (a : M) {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet) :
    ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ x ∈ K,
      m ≤ chartVolumeDensity (I := I) a x ∧ chartVolumeDensity (I := I) a x ≤ B := by
  let _ : IsManifold I (0 + 1) M := by
    simpa using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 F (fun x : M => TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hd : ContinuousOn (chartVolumeDensity (I := I) a) K :=
    (contMDiffOn_chartVolumeDensity (I := I) (n := 0) a).continuousOn.mono hKa
  rcases K.eq_empty_or_nonempty with he | hn
  · subst K
    exact ⟨1, 1, by norm_num, by norm_num, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hn hd
  obtain ⟨B, hB⟩ := hK.bddAbove_image hd
  exact ⟨chartVolumeDensity (I := I) a x₀, max B 0,
    chartVolumeDensity_pos a (hKa hx₀), le_max_right _ _,
    fun x hx => ⟨hmin hx, (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩⟩

end Smoothability
