/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.CompactLipschitzProduct
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Bounded compact Lipschitz extension of original local data. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Original data Lipschitz on an open domain have a globally Lipschitz compact
extension agreeing near any compact subset, preserving the original absolute
bound. The compact extension's Lipschitz constant is constructed, not assumed. -/
theorem exists_bounded_compact_lipschitz_eq_near
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {K U : Set M} {L : ℝ≥0}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ∀ x ∈ U, ∀ y ∈ U,
      edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x ∈ U, |f x| ≤ A) :
    ∃ (F : M → ℝ) (C : ℝ≥0),
      (∀ x y, edist (F x) (F y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      HasCompactSupport F ∧ tsupport F ⊆ U ∧ (∀ x, |F x| ≤ A) ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  obtain ⟨G₀, hG₀, heq₀⟩ := (show LipschitzOnWith L f U from hf).extend_real
  let G := fun x => max (-A) (min A (G₀ x))
  have hG : LipschitzWith L G := (hG₀.const_min A).const_max (-A)
  have hGb (x : M) : |G x| ≤ A :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hGeq (x : M) (hx : x ∈ U) : G x = f x := by
    dsimp only [G]
    rw [← heq₀ hx, min_eq_right (abs_le.mp (hbound x hx)).2,
      max_eq_right (abs_le.mp (hbound x hx)).1]
  obtain ⟨χ, hχ, hχc, hχone, hχU, hχb⟩ :=
    Analysis.exists_mfd_bump (I := I) hK hU hKU
  obtain ⟨C, hC, hFc⟩ := exists_intrinsic_lipschitz_compact_mul g hχ hχc hG
  refine ⟨fun x => χ x * G x, C, hC, hFc, tsupport_mul_subset_left.trans hχU, ?_, ?_⟩
  · intro x
    have hh := hχb (mem_range_self x)
    rw [abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_mul_of_nonneg_left (hGb x) hh.1).trans
      ((mul_le_mul_of_nonneg_right hh.2 hA).trans_eq (one_mul A))
  · intro x hx
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx), hU.mem_nhds (hKU hx)]
      with y hy hyU
    rw [show χ y = 1 from hy, one_mul, hGeq y hyU]
end DifferentialGeometry
