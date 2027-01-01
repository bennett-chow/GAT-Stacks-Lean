/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.VolumeDichotomy.PublishedRegularSlice

/-! # Published inputs on the actual future-continuous noncollapsed limit

Bamler III, arXiv:2009.03243v2, RF-30-arxiv-2.tex §15.1 assumes a
future-continuous H_n-concentrated full-support limit with singleton pole.
These restricted input types retain those hypotheses. Tangent closed-source
normal form remains a source-derived diagonal consequence, not a claim of
formal derivation from the literal published theorem. No new axiom is added.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.SmoothFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- Tangent-structure input restricted to the source-faithful limit category. -/
def FutureContinuousClosedTangentGeometryStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N] : Prop :=
  Module.finrank ℝ E = 4 → ∀ {h : ℝ} (hh : 0 ≤ h) (L : ℝ)
    (Q : MetricFlowPair.{u} (Iic h)),
    Q.flow.IsFutureContinuous → Q.flow.IsHConcentrated (bamlerHn 4) →
    Q.HasSingletonSlice h →
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) →
    ∀ (hfull : Q.times = Iic h) {b : ℝ} (hb : b < h),
    ∀ z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩,
      Nonempty (ClosedLimitTangentGeometry (E := E) (N := N) Q hfull hb z)


/-- Reference-chart input in the same future-continuous limit category. -/
def FutureContinuousClosedLimitRegularSliceExistenceStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N] : Prop :=
  Module.finrank ℝ E = 4 → ∀ {h : ℝ} (hh : 0 ≤ h) (L : ℝ)
    (Q : MetricFlowPair.{u} (Iic h)),
    Q.flow.IsFutureContinuous → Q.flow.IsHConcentrated (bamlerHn 4) →
    Q.HasSingletonSlice h →
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) →
    ∀ hfull : Q.times = Iic h, ∀ {b : ℝ} (_hb : b < h),
      ∃ φ : (closedLimitStrictPast Q hfull).RegularChart,
        φ.dim = 4 ∧ b ∈ φ.openTimes ∧ Nonempty φ.Carrier


end RicciFlow.VolumeDichotomy
