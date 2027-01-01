/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastSingularCoverAtPole
import RicciFlow.VolumeDichotomy.ClosedLimitSliceStarMass
import RicciFlow.VolumeDichotomy.ClosedStrongLineRegularGeometry
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation

/-! # Pole-centered singular covers on the actual closed diagonal -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler III v2, Theorem 15.28(a), `Thm_SS_dimension_bound_limit_a`, restricted
to the four-dimensional singular complement in the strict past. Centers of
the covering balls belong to the full flow and may have pole time. -/
def ClosedTerminalPoleSingularCoverStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u) [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (L : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
      Q.flow.IsHConcentrated (bamlerHn 4) →
      Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) →
      ∀ (p : Q.flow.Slice ⟨h,full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A d : ℝ≥0), 2 < d →
        ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ C : Finset Q.flow.SpaceTime,
          (closedPastOriginalPoint Q full '' ({w | ¬(closedLimitStrictPast Q full).HasLocalDimension
            w 4} ∩ closedPastPoleCoverWindow Q full p s A) ⊆ ⋃ c ∈ C, Q.flow.starBall c r) ∧
          (C.card : ℝ) ≤ K*(r : ℝ)^(-(d : ℝ))

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The source covering statement gives the codimension bound on the
particular full-support, concentrated presentation used by the consumer. -/
theorem ClosedNoncollapsedLimitPresentation.singular_dimension_of_pole_covers
    [CompactSpace N] [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = 4)
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h) (hfuture : Q.flow.IsFutureContinuous) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (hc : ClosedTerminalPoleSingularCoverStatement E N) :
    (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2 := by
  obtain ⟨p⟩ := Q.nonempty_slice ⟨h,full.ge (mem_Iic.mpr le_rfl)⟩
  exact closedPast_singularDimension_of_pole_covers Q full hH p
    (hc hdim hh L Q full hfuture hpole hH ⟨P⟩ p)

/-- Almost every time of the prescribed split scalar blow-up is everywhere
regular in dimension four under the pole-centered covering estimate. -/
theorem CandidateCanonicalLimitWitness.ae_regular_scalar_diagonal_of_pole_covers
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hcovers : ClosedTerminalPoleSingularCoverStatement E N)
    {h b : ℝ} (hh : 0 ≤ h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2)
    (j : ℕ → ℕ) (p : ℕ → M)
    (hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (p n) (hq n) (hs n))
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (j n) (p n) (hq n) hh (hs n)))
    (L : InteriorGaussianSplit X.strictPast) :
    ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ y : X.strictPast.Slice ⟨t,ht⟩,
      X.strictPast.HasLocalDimension ⟨⟨t,ht⟩,y⟩ 4 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let V := fun n => scalarDiagonalTail W.source n (q n)
  let D := X.closedNoncollapsedPresentation hh
    (fun n => (V n).scalarRecanonicalMetric (j n) (hq n))
    (fun n => (V n).scalarRecanonicalRicciFlowOn (n := n) (j n) (hq n) (hs n) le_rfl)
    (fun n => W.scalarClosedCenter n (q n) (V n) (p n) (j n)) b hN
  have hc := D.singular_dimension_of_pole_covers W.source.dimension X.allTimes X.futureContinuous
    X.pole (by simpa only [W.source.dimension] using (X.bounds _ Subset.rfl).concentrated) hcovers
  apply L.ae_all_hasLocalDimension
    (Bamler.MetricFlow.IsHConcentrated.restrict _ (X.bounds _ Subset.rfl).concentrated _)
  exact hc.trans_lt (by norm_num)

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Recover the original all-pole strong splitting conclusion using pole-centered covers
on the actual concentrated limit of the original source flows. -/
theorem closedFourDimensionalStrongLimitLine_of_regular_geometry_and_pole_covers
    (hgeom : ClosedStrongLineRegularGeometryStatement E N)
    (hcovers : ClosedTerminalPoleSingularCoverStatement E N) :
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
  have hd := P.singular_dimension_of_pole_covers hdim X.allTimes X.futureContinuous X.pole
    (by simpa only [hdim] using (X.bounds _ Subset.rfl).concentrated) hcovers
  exact ⟨P.interiorGaussianSplit_of_regular_geometry hdim X.allTimes
    (X.bounds _ Subset.rfl).concentrated hd D⟩

variable [CompactSpace N] [NeZero (Module.finrank ℝ E)]

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Each prescribed earlier time admits a four-dimensional chart. Both its
mass estimate and its covering estimate use the original closed presentation. -/
theorem futureContinuousClosedLimitRegularSliceExistence_of_pole_covers
    (hc : ClosedTerminalPoleSingularCoverStatement E N) :
    FutureContinuousClosedLimitRegularSliceExistenceStatement E N := by
  intro hdim h hh L Q hfuture hH hpole hP full t ht
  obtain ⟨P⟩ := hP
  obtain ⟨c,hcpos,hball⟩ := P.strictPast_slice_star_mass hdim full hH ht
  have hcodim := P.singular_dimension_of_pole_covers hdim full hfuture hpole hH hc
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let F := Q.flow.restrict ι
  have hprob : IsProbabilityMeasure
      (Q.conjugate.probability ⟨t,ι ht⟩ : Measure (Q.flow.Slice ⟨t,ι ht⟩)) := inferInstance
  exact @exists_regularChart_of_slice_star_mass (Iio h) F (bamlerHn 4)
    (IsHConcentrated.restrict Q.flow hH ι) hcodim ⟨t,ht⟩
    (Q.conjugate.probability ⟨t,ι ht⟩ : Measure (Q.flow.Slice ⟨t,ι ht⟩)) hprob (1/2) c
    (by norm_num : (0:ℝ≥0) < 1/2) hcpos hball

end RicciFlow.VolumeDichotomy
