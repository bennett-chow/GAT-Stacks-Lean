/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFromRegularProduct
import RicciFlow.VolumeDichotomy.ClosedLineFactorSpatialCompletion
import RicciFlow.VolumeDichotomy.ClosedStrongLineAdmissibleDefect

/-! # Remaining geometry of strong line splitting on the regular locus

Bamler III v2, proof of Theorem 15.50, uses the ambient-distance conclusion
of `Thm_SS_dimension_bound_limit_c` and uniqueness of bounded heat evolution
on the regular part in `Thm_SS_dimension_bound_limit_d`. These furnish the
spatial and joint-kernel inputs recorded below.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open UniformSpace
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A spatial splitting on the regular part preserves the original ambient
distances. The joint heat law is tested between regular points using the
zero-section projection dictated by those maps. -/
structure ClosedStrongLineRegularGeometry {h : ℝ} (F : MetricFlow.{u} (Iio h)) where
  fiber : Iio h → Type u
  [metric : ∀ t, MetricSpace (fiber t)]
  embed : ∀ t, WithLp 2 (fiber t × ℝ) → F.Slice t
  isometry : ∀ t, Isometry (embed t)
  covers_regular : ∀ t (x : F.Slice t), F.HasLocalDimension ⟨t,x⟩ 4 → x ∈ range (embed t)
  regular_transition :
    ∀ e : ∀ t, WithLp 2 (Completion (fiber t) × ℝ) ≃ᵢ F.Slice t,
    (∀ t (x : fiber t) (z : ℝ), e t (WithLp.toLp 2 ((x : Completion (fiber t)),z)) =
      embed t (WithLp.toLp 2 (x,z))) →
    ∀ s t (hst : s < t) (y : F.Slice t), F.HasLocalDimension ⟨t,y⟩ 4 →
      (F.kernel s t hst.le y).restrict {x | F.HasLocalDimension ⟨s,x⟩ 4} ≤
        (closedLineZeroSectionProductRow F (fun t => Completion (fiber t)) e s t hst.le y :
          Measure _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]

/-- At an actual classical limit the spatial, kernel, and factor completions
apply at the same points of the original strict past. -/
def ClosedNoncollapsedLimitPresentation.interiorGaussianSplit_of_regular_geometry
    [NeZero (Module.finrank ℝ E)] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (D : ClosedStrongLineRegularGeometry (closedLimitStrictPast Q full)) :
    InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  let F := closedLimitStrictPast Q full
  letI := D.metric
  have hdense (t : Iio h) : DenseRange (D.embed t) :=
    (P.dense_four_regular_poles hdim full hH hd t).mono (fun _ hx => D.covers_regular t _ hx)
  let e := closedLineSpatialCompletionSliceIsometry F D.fiber D.embed D.isometry hdense
  exact P.interiorGaussianSplit_of_regular_zeroSection hdim full hH hd
    (fun t => Completion (D.fiber t)) e (D.regular_transition e
      (closedLineSpatialCompletionSliceIsometry_apply F D.fiber D.embed D.isometry hdense))

/-- The unproved regular-locus consequences of the closed-flow splitting
theorem, posed on actual splitting windows contained in the source slab. -/
def ClosedStrongLineRegularGeometryStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u) [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ,E) N)
      (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
      (p : ℕ → N) (ε : ℕ → ℝ),
      let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      (∀ᶠ n in atTop, Icc (splittingStart h (ε n) 1) (splittingEnd h (ε n) 1) ⊆
        (closedPoleSlab n h hh).carrier) →
      (∀ᶠ n in atTop, IsStronglySplit (g n) (K n) h (ε n) 1 (p n) 1) →
      (∃ L : ℝ, ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h-1) h (p n)) →
      ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
        (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
        Nonempty (ClosedStrongLineRegularGeometry X.strictPast)

/-- Recover the exact all-pole, all-transition input of Proposition 2.2.
Both independent geometric inputs remain explicit. -/
theorem closedFourDimensionalStrongLimitLine_of_regular_geometry
    (hgeom : ClosedStrongLineRegularGeometryStatement E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N) :
    ClosedFourDimensionalStrongLimitLine E N := by
  intro _ _ hdim h hh g hg p ε K hpos hε hsplit hN X
  let δ := closedStrongLineAdmissibleDefect ε
  obtain ⟨D⟩ := hgeom hdim hh g hg p δ
    (Eventually.of_forall (closedStrongLineAdmissibleDefect_pos ε))
    (closedStrongLineAdmissibleDefect_tendsto hε)
    (Eventually.of_forall (closedStrongLineAdmissibleDefect_window hh ε))
    (closedStrongLine_eventually_admissible hh g hg p hpos hsplit) hN X
  obtain ⟨L,hL⟩ := hN
  let P := X.closedNoncollapsedPresentation hh g hg p L hL
  have hd := hcodim hdim hh L X.limit X.allTimes X.futureContinuous X.pole ⟨P⟩
  exact ⟨P.interiorGaussianSplit_of_regular_geometry hdim X.allTimes
    (X.bounds _ Subset.rfl).concentrated hd D⟩

end RicciFlow.VolumeDichotomy
