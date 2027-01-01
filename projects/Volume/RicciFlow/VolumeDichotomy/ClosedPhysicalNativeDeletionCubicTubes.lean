/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCubicTubesOnPhysicalSolitonSlices

/-! # Cubic tubes of the actual native dimension defect on every physical time slice -/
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

private theorem nativeSlice_mem_range_iff_dimension {I : Set ℝ} (F : MetricFlow.{u} I)
    (t : I) (n : ℕ) (y : F.Slice t) :
    y ∈ range (SliceManifold.toSlice (F := F) (n := n) t.2) ↔ F.HasLocalDimension ⟨t,y⟩ n := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨φ,⟨ht,hn⟩,w,rfl⟩ := z.exists_eq_toSliceManifold
    exact ⟨φ,hn,ht.2,⟨w,⟨t,ht.1⟩⟩,rfl⟩
  · rintro ⟨φ,hn,near,hit⟩
    let xr : F.regularPart := ⟨⟨t,y⟩,φ,near,hit⟩
    let z : SliceManifold F t n := ⟨xr,rfl,φ,hn,φ.mem_range_toRegularPartChart near hit⟩
    exact ⟨z,rfl⟩

/-- The excluded set in a physical time slice is the complement of its actual native
four-dimensional manifold. Any Lipschitz coordinate image satisfies the cubic tube
bound, with the center transported by the original soliton action. -/
theorem original_physical_native_deletion_cubic_tubes (dim : Module.finrank ℝ E = 4)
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
      ∀ s : Iio (0 : ℝ), HasCubicCoordinateTubeBound (A.phiInv (q s) o)
        (range (SliceManifold.toSlice (F := S.flow) (n := 4) (a s).2))ᶜ := by
  intro T S a q V e mass hT X met measurable borel A D hit o Z dense drift s
  have time : S.times = Iio 0 := P.originalOpenPairs_times full none
  have openS : IsOpen S.times := time.symm ▸ isOpen_Iio
  have ord : S.times.OrdConnected := time.symm ▸ ordConnected_Iio
  have left (t : Iio (0 : ℝ)) : IsLeftAccumulationTime (Iio (0 : ℝ)) t :=
    isLeftAccumulationTime_of_isOpen isOpen_Iio t.2
  have leftS (t : S.times) : IsLeftAccumulationTime S.times t :=
    isLeftAccumulationTime_of_isOpen openS t.2
  have same (x : X) : A.phiInv (q s) x ∈
      range (SliceManifold.toSlice (F := S.flow) (n := 4) (a s).2) ↔
      (closedLimitStrictPast Q full).HasLocalDimension ⟨s,A.phiInv (q s) x⟩ 4 := by
    let y := A.phiInv (q s) x
    exact (nativeSlice_mem_range_iff_dimension S.flow (a s) 4 y).trans
      ((hasLocalDimension_restrict_iff (F := Q.flow) inter_subset_right ord
        (openS.preimage continuous_subtype_val) leftS ⟨a s,y⟩ 4).trans
      (hasLocalDimension_restrict_iff (F := Q.flow)
        (show Iio (0 : ℝ) ⊆ Q.times from Iio_subset_Iic_self.trans full.ge)
        ordConnected_Iio (isOpen_Iio.preimage continuous_subtype_val) left ⟨s,y⟩ 4).symm)
  apply solitonModel_physical_slice_cubic_tubes A (q s) s.2
  have sets : A.phiInv (q s) ⁻¹' (range (SliceManifold.toSlice (F := S.flow)
      (n := 4) (a s).2))ᶜ =
      {x : X | ¬ (closedLimitStrictPast Q full).HasLocalDimension ⟨s,A.phiInv (q s) x⟩ 4} :=
    Set.ext fun x => not_congr (same x)
  rw [sets]
  intro k U f L lip
  obtain ⟨C,positive,r,pos,bound⟩ := P.original_fixed_slice_dimension_defect_cubic_tubes
    dim full terminal conc h17 hthree σ mono K cover mass A D hit o Z dense drift k U f L lip
  exact ⟨C,positive,r,pos,bound s⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
