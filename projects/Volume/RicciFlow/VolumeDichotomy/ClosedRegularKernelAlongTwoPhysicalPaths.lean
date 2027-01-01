/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartSpacetimePath

/-! # Continuity of the ordinary kernel for two varying regular chart paths -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Simultaneously varying earlier and later times and spatial points preserve
continuity of the actual kernel on the prescribed parameter domain. -/
theorem closedRegularChart_continuousOn_kernel_on_two_paths {P : Type*} [TopologicalSpace P]
    (A B : F.RegularChart) (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {D : Set P} (s t : P → ℝ) (y : P → A.Carrier) (x : P → B.Carrier)
    (cs : ContinuousOn s D) (ct : ContinuousOn t D) (cy : ContinuousOn y D)
    (cx : ContinuousOn x D) (hs : ∀ r ∈ D, s r ∈ interior A.times)
    (ht : ∀ r ∈ D, t r ∈ B.times) (prior : ∀ r ∈ D, s r < t r) :
    ContinuousOn (fun r => B.chartValue (fun z => A.chartValue (F.regularPartHeatKernel z)
      (s r) (y r)) (t r) (x r)) D := by
  let S (r : D) : A.times := ⟨s r.val,interior_subset (hs r.val r.property)⟩
  let T (r : D) : B.times := ⟨t r.val,ht r.val r.property⟩
  let Y (r : D) := A.toSpaceTime (y r.val,S r)
  let X (r : D) := B.toSpaceTime (x r.val,T r)
  have cS : Continuous S := (continuousOn_iff_continuous_domRestrict.mp cs).subtype_mk _
  have cT : Continuous T := (continuousOn_iff_continuous_domRestrict.mp ct).subtype_mk _
  have cY : Continuous Y := A.isOpenEmbedding_toSpaceTime.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp cy).prodMk cS)
  have cX : Continuous X := B.isOpenEmbedding_toSpaceTime.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp cx).prodMk cT)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have kernel : Continuous (fun r : D => F.regularPartHeatKernel (X r) (Y r)) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hdim : F.HasLocalDimension (Y r) A.dim := ⟨A,rfl,mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (hs r.val r.property)),⟨(y r.val,S r),rfl⟩⟩
    have ordered : (Y r).time.val < (X r).time.val := prior r.val r.property
    have cont := (cX.prodMk cY).continuousAt (x := r)
    by_cases dim : A.dim = 0
    · exact (continuousAt_regularPartHeatKernel_of_dim_eq_zero hI past (dim ▸ hdim) ordered).comp
        (f := fun r : D => (X r,Y r)) cont
    · exact (continuousAt_regularPartHeatKernel hI past (Nat.pos_of_ne_zero dim) hdim ordered).comp
        (f := fun r : D => (X r,Y r)) cont
  apply kernel.congr
  intro r
  change F.regularPartHeatKernel (X r) (Y r) =
    B.chartValue (fun z => A.chartValue (F.regularPartHeatKernel z) (s r.val) (y r.val))
      (t r.val) (x r.val)
  rw [B.chartValue_of_mem _ (ht r.val r.property),
    A.chartValue_of_mem _ (interior_subset (hs r.val r.property))]


end RicciFlow.VolumeDichotomy
