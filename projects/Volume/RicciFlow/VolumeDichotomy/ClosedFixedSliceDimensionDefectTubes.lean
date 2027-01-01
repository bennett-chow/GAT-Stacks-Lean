/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFixedSliceEqualsPersistentDimensionDefect
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularChartTubes

/-! # Cubic tubular volume for the intrinsic singular set, uniformly in the slice -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory Metric Bamler.SmoothFlow
open scoped ENNReal Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A single cubic tube bound works on every negative slice. The deletion consists of
the points that fail native dimension four on that particular slice, in the same model
coordinates fixed by the characteristic action. -/
theorem original_fixed_slice_dimension_defect_cubic_tubes (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (mono : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let a (s : Iio (0 : ℝ)) : S.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let q (s : Iio (0 : ℝ)) : T := ⟨s,(a s).2.2,s.2⟩
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s 4
    let e (s : Iio (0 : ℝ)) (x : V s) := SliceManifold.toSlice (F := S.flow) (a s).2 x.val
    (∀ (s t : S.times) (st : s < t) (x : S.flow.Slice t),
      S.flow.kernel s t st.le x (⋃ i : {j // (s : ℝ) ∈ interior (K j).lim.times},
        range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)) = 1) →
    ∀ {hT : IsSolitonTimes T} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (A : SolitonModel hT (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
      (D : (s t : Iio (0 : ℝ)) → V s → V t),
      (∀ s t y, A.phiInv (q t) (A.phi (q s) (e s y)) = e t (D s t y)) →
      ∀ (o : X) (Z : Set X), Dense Z →
      (∀ k : ℕ, ∃ B : ℝ≥0, ∀ (s t : T) (st : s ≤ t),
        (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ Z,
        (∫⁻ y, edist (A.phiInv s x) y ∂Q.flow.kernel
          ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          (B * NNReal.sqrt (Real.toNNReal ((t : ℝ)-s)) : ℝ≥0∞)) →
      ∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
        LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ s : Iio (0 : ℝ),
          let bad := {x : X | ¬ (closedLimitStrictPast Q full).HasLocalDimension
            ⟨s,A.phiInv (q s) x⟩ 4}
          ∀ r, 0 < r → r < R →
            volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) < ⊤ ∧
            volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤ C*r^3 := by
  intro T S a q V e mass hT X met measurable borel A D hit o Z dense drift k U f L lip
  obtain ⟨C,hC,R,hR,all⟩ := P.persistent_singular_coordinate_tube_volume dim full terminal conc
    h17 hthree A o Z dense drift k U f L lip
  refine ⟨C,hC,R,hR,?_⟩
  intro s
  have same := P.original_fixed_slice_defect_eq_persistent_defect dim full terminal conc
    h17 hthree σ mono K cover mass A D hit s
  dsimp only
  rw [same]
  exact all

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
