/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteHeatComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive

/-! # Comparison and positivity on complete flows

We first apply heat comparison directly to a complete bounded-curvature
Ricci flow. Its cutoffs follow from the curvature and completeness hypotheses.
A nonflat mark then rules out a flat earlier slice. On the ancient
nonnegative models the scalar curvature has a positive floor on each
compact spacetime set, including compact sets meeting the terminal slice. -/

noncomputable section

namespace RicciFlow.CompleteMaximum

open Bundle Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : RealTimeInterval}

section Heat

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The bounded weak heat principle on an actual complete Ricci-flow slab.
The squared curvature bound is global on the slab. An upper bound for the
subsolution suffices. The right endpoint uses the time derivative from the left. -/
theorem bounded_heat_subsolution_nonpositive [NeZero (Module.finrank ℝ E)]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T K C : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hreg : Ioc 0 T ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric 0)) (hK : 0 ≤ K)
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (u : ℝ → M → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × M => u z.1 z.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hinit : ∀ x : M, u 0 x ≤ 0) (hbound : ∀ t ∈ Icc 0 T, ∀ x : M, u t x ≤ C)
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift (flowG S) T (fun _ _ => 0) u t x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x : M, u t x ≤ 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnorm : ∀ t ∈ Icc 0 T, ∀ x : M,
      nablaKRm04NormSqIntrinsic (I := I) S 0 t x ≤ K := by
    intro t ht x
    simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using
      hcurv t ht x
  exact DifferentialGeometry.Analysis.nonpositive_of_heat_subsolution_and_cutoffs
    (flowG S) T hT u C hcont htime hspace hinit hbound hheat
    (nonempty_shi_barrier_cutoff_data_of_solution S hS hT hslab hreg hcomplete hK hnorm)
-- End of bounded_heat_subsolution_nonpositive

end Heat

section Pointed

variable (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance : TopologicalSpace F.M := F.topology
local instance : ChartedSpace H F.M := F.charted
local instance : IsManifold I ∞ F.M := F.smooth
local instance : T2Space F.M := F.t2
local instance : SigmaCompactSpace F.M := F.sigmaCompact

/-- A later nonflat mark forces a point of strictly positive full curvature
norm squared on each prescribed earlier slice. No sign of curvature is required. -/
theorem earlier_slice_has_curvature
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ico a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, MetricComplete (F.atTime (I := I) t))
    (hcurv : ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x : F.M, F.rmNormSq (I := I) t x ≤ K)
    (p : F.M) (hmark : F.rmNormSq (I := I) b p ≠ 0) :
    ∃ x : F.M, 0 < F.rmNormSq (I := I) a x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  by_contra! h
  have hflat (x : F.M) : F.rmNormSq (I := I) a x = 0 :=
    le_antisymm (h x) (normSq0S_nonneg (F.S.base.metric a) x 4 (F.S.base.rm04 a x))
  exact hmark (complete_forward_flatness F hab hslab hreg hcomplete hcurv hflat b
    (right_mem_Icc.mpr hab.le) p)
-- End of earlier_slice_has_curvature

/-- All observation scales are well-defined on a fixed compact spacetime window.
The floor belongs to the chosen compact set; the manifold can be noncompact. -/
theorem positive_scalar_floor_on_compact
    {κ : ℝ} (hF : IsAncientKappaSolution κ F) (C : Set (ℝ × F.M)) (hC : IsCompact C)
    (hwindow : ∀ z ∈ C, z.1 ≤ 0) : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ C, m ≤ F.S.scalar z.1 z.2 := by
  by_cases hne : C.Nonempty
  · have hcont : ContinuousOn (fun z : ℝ × F.M => F.S.scalar z.1 z.2) C :=
      F.isSolution.scalarCont.mono fun z hz =>
        ⟨by simpa only [hF.carrier_eq, mem_Iic] using hwindow z hz, mem_univ _⟩
    obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hcont
    exact ⟨F.S.scalar z.1 z.2, ancientKappa_scalar_pos F hF (hwindow z hz) z.2,
      fun _ hw => hmin hw⟩
  · exact ⟨1, zero_lt_one, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
-- End of positive_scalar_floor_on_compact

end Pointed

end RicciFlow.CompleteMaximum
