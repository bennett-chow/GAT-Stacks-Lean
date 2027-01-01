/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Coordinate arguments use
DifferentialGeometry at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Bundle/TangentChart.lean and Geometry/Exponential/DiagonalExponential/LocalInverse.lean.
Adapted material remains under Apache License 2.0. See
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-!
# A smooth local inverse on an actual open domain

The C1 inverse fixes one branch before the smooth upgrade on its source.
-/
noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Coordinates

section SmoothInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- A smooth map on an open neighborhood with invertible derivative at the
specified point has a smooth local inverse there. The C1 inverse determines the
single branch before the existing smooth upgrade is applied on its source. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn_infty
    {f : M → N} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I J ∞ f U)
    (hD : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  have hf1 : ContMDiffAt I J 1 f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  obtain ⟨Ψ, hxΨ, hEqΨ⟩ :=
    contMDiffAt_isLocalDiffeomorphAt_of_mfderiv (I := I) (J := J) (n := 1)
      le_rfl (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤)) hf1 hD
  have hV : IsOpen (U ∩ Ψ.source) := hU.inter Ψ.open_source
  have hinv : ∀ z ∈ U ∩ Ψ.source,
      (fderiv ℝ (writtenInExtChartAt I J z f) (extChartAt I z z)).IsInvertible := by
    intro z hz
    have hloc : IsLocalDiffeomorphAt I J 1 f z := ⟨Ψ, hz.2, hEqΨ⟩
    have hDz : (mfderiv I J f z).IsInvertible :=
      ⟨hloc.mfderivToContinuousLinearEquiv one_ne_zero,
        hloc.mfderivToContinuousLinearEquiv_coe one_ne_zero⟩
    exact ((hf.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt
      (by simp)).isInvertible_mfderiv_iff.mp hDz
  obtain ⟨Φ, hxΦ, _, hEqΦ⟩ :=
    exists_partialDiffeomorph_of_contMDiffOn_infty (I := I) (J := J)
      hV ⟨hx, hxΨ⟩ (hf.mono inter_subset_left) hinv
  exact ⟨Φ, hxΦ, hEqΦ⟩

end SmoothInverse
end DifferentialGeometry.Coordinates

end
