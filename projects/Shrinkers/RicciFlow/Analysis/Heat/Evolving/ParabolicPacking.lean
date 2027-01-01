/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall
import RicciFlow.Combinatorics.SetFamily.FinitePacking

/-! # Actual P-star covers from finite packing bounds -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A finite packing bound for actual small P-star balls yields a cover
by actual balls of radius R>=3r. Every center lies in the original set S,
which may be infinite or empty. This is a packing-to-cover construction
engine; the quantitative geometric packing bound remains a separate input. -/
theorem exists_finset_kernelParabolicBall_cover_of_packing_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (S : Set (M × ℝ)) (N : ℕ) {r R : ℝ≥0} (hr : 0 < r) (hR : 3 * r ≤ R)
    (hxb : ∀ x ∈ S, x.2 ≤ b) (hb : ∀ x ∈ S, a ≤ x.2 - (R ^ 2 : ℝ≥0))
    (hbound : ∀ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ S →
      (u : Set (M × ℝ)).PairwiseDisjoint (fun x => kernelParabolicBall hK x r) → u.card ≤ N) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ S ∧
      (u : Set (M × ℝ)).PairwiseDisjoint (fun x => kernelParabolicBall hK x r) ∧
      u.card ≤ N ∧ S ⊆ ⋃ x ∈ u, kernelParabolicBall hK x R := by
  have hrR : r ≤ R := by nlinarith
  have hrrR : 2 * r + r ≤ R := by nlinarith
  have hsmall (x : M × ℝ) (hx : x ∈ S) : a ≤ x.2 - (r ^ 2 : ℝ≥0) :=
    (hb x hx).trans (sub_le_sub_left
      (show ((r ^ 2 : ℝ≥0) : ℝ) ≤ (R ^ 2 : ℝ≥0) from
        pow_le_pow_left₀ (by positivity) hrR 2) _)
  apply exists_finset_cover_of_pairwiseDisjoint_card_le S
    (fun x => kernelParabolicBall hK x r) (fun x => kernelParabolicBall hK x R) N
    (fun x hx => ⟨x, mem_kernelParabolicBall_self hK x r (hxb x hx) (hsmall x hx) hr⟩)
    hbound
  intro x hx y hy hinter
  have hbase : a ≤ y.2 - ((2 * r + r) ^ 2 : ℝ≥0) :=
    (hb y hy).trans (sub_le_sub_left
      (show (((2 * r + r) ^ 2 : ℝ≥0) : ℝ) ≤ (R ^ 2 : ℝ≥0) from
        pow_le_pow_left₀ (by positivity) hrrR 2) _)
  exact kernelParabolicBall_mono hK hg hSR y hrrR (hb y hy)
    (kernelParabolicBall_subset_of_overlap hK hg hSR x y r r hbase hinter
      (mem_kernelParabolicBall_self hK x r (hxb x hx) (hsmall x hx) hr))

end RicciFlow.Analysis.Heat.Evolving
