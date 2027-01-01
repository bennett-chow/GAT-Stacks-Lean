/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalNativeDeletionCubicTubes
import RicciFlow.VolumeDichotomy.ClosedFullMassAtlasCoversEachNativeSlice

import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # A single closed deletion for all original negative slice times -/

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

/-- A spatial isometry preserves the cubic bound for arbitrary Lipschitz coordinate tests. -/
private theorem cubic_tubes_isometric_preimage {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (o : X) (B : Set Y) (tubes : HasCubicCoordinateTubeBound (e o) B) :
    HasCubicCoordinateTubeBound o (e ⁻¹' B) := by
  intro k U f L hf
  let V := e.symm ⁻¹' U
  have maps : MapsTo e.symm V U := fun _ h => h
  have transfer := tubes k V (f ∘ e.symm) (L * 1)
    (hf.comp e.symm.isometry.lipschitzWith.lipschitzOnWith maps)
  have image : (f ∘ e.symm) '' ((closedBall (e o) (k : ℝ) ∩ B) ∩ V) =
      f '' ((closedBall o (k : ℝ) ∩ e ⁻¹' B) ∩ U) := by
    ext y
    constructor
    · rintro ⟨z,⟨⟨ball,inside⟩,inU⟩,rfl⟩
      refine ⟨e.symm z,⟨⟨?_,?_⟩,inU⟩,rfl⟩
      · change dist (e.symm z) o ≤ k
        simpa only [← e.dist_eq (e.symm z) o,e.apply_symm_apply] using
          (show dist z (e o) ≤ k from ball)
      · change e (e.symm z) ∈ B
        simpa only [e.apply_symm_apply] using inside
    · rintro ⟨z,⟨⟨ball,inside⟩,inU⟩,rfl⟩
      refine ⟨e z,⟨⟨?_,inside⟩,?_⟩,?_⟩
      · change dist (e z) (e o) ≤ k
        rw [e.dist_eq]
        exact ball
      · simpa only [V,mem_preimage,e.symm_apply_apply] using inU
      · exact congrArg f (e.symm_apply_apply z)
  simpa only [image] using transfer

private theorem original_distance_on_negative_model_time
    (s : ↥(Q.times ∩ Iio (0 : ℝ))) (x y : (tangentNegativeFlow Q).Slice s) :
    @dist ((P.originalOpenPairs none).flow.Slice ⟨s,s.2.2,s.2.1⟩) _ x y =
      @dist ((tangentNegativeFlow Q).Slice s) _ x y := rfl

/-- Every physical negative slice has the same deleted set in the model coordinates.
It is closed and its coordinate tubes have cubic volume decay. -/
theorem original_common_closed_cubic_defect (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (radius : BamlerCurvatureRadiusStatement E N)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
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
      ∃ B : Set X, IsClosed B ∧ HasCubicCoordinateTubeBound o B ∧
        ∀ s : S.times, A.phiInv ⟨s,s.2.2,s.2.1⟩ ⁻¹'
          (range (SliceManifold.toSlice (F := S.flow) (n := 4) s.2))ᶜ = B := by
  intro T S a q V e mass hT X met measurable borel A D hit o Z dense drift
  have h17 := radius.toUnitSplitStatic
  have three := radius.toClosedPastThreeSplitUnitRegularity
  let b : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let regular (s : Iio (0 : ℝ)) := range (SliceManifold.toSlice (F := S.flow) (n := 4) (a s).2)
  let iso : X ≃ᵢ S.flow.Slice (a b) := {
    toFun := A.phiInv (q b)
    invFun := A.phi (q b)
    left_inv := A.phi_phiInv (q b)
    right_inv := A.phiInv_phi (q b)
    isometry_toFun := by
      apply Isometry.of_dist_eq
      intro x y
      refine (P.original_distance_on_negative_model_time (q b) _ _).trans ?_
      have eq := A.dist_eq (q b) (A.phiInv (q b) x) (A.phiInv (q b) y)
      simpa only [A.phi_phiInv,show solitonScale (q b) = 1 by norm_num [solitonScale,q,a,b],
        NNReal.coe_one,one_mul] using eq }
  have whole := P.original_full_mass_atlas_covers_native_slice dim full terminal conc h17 three
    σ mono K cover mass
  have transport (s t : Iio (0 : ℝ)) (x : X) (hx : A.phiInv (q s) x ∈ regular s) :
      A.phiInv (q t) x ∈ regular t := by
    obtain ⟨y,hy⟩ := hx
    let yt : V s := ⟨y,by
      change y ∈ P.originalAtlasSliceDomain σ K s 4
      rw [whole s]
      exact mem_univ y⟩
    have src : e s yt = A.phiInv (q s) x := hy
    have mapped := hit s t yt
    rw [src,A.phi_phiInv] at mapped
    exact ⟨(D s t yt).val,mapped.symm⟩
  have physical := P.original_physical_native_deletion_cubic_tubes dim full terminal conc h17 three
    σ mono K cover mass A D hit o Z dense drift b
  refine ⟨iso ⁻¹' (regular b)ᶜ,?_,cubic_tubes_isometric_preimage iso o _ physical,?_⟩
  · exact (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := S.flow) (a b).2
      (by decide : (4 : ℕ) ≠ 0)).isOpen_range.isClosed_compl.preimage iso.continuous
  · intro t
    let s : Iio (0 : ℝ) := ⟨t,t.2.1⟩
    ext x
    change (A.phiInv (q s) x ∉ regular s) ↔ (A.phiInv (q b) x ∉ regular b)
    exact not_congr ⟨transport s b x,transport b s x⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
