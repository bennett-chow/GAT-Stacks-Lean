/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedSplittingDefectPullback
import RicciFlow.VolumeDichotomy.ClosedChartSignedHeatRigidity
import DifferentialGeometry.Topology.Manifold.OpenCoverLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # The signed height on the union of the actual regular slice charts

The height on the open slice is the restriction of the single spacetime
function. Its smoothness, unit gradient and vanishing Hessian descend from
its values on the prescribed chart maps. This gives a single vector field
and Laplacian for the compact heat pairing across chart boundaries.
-/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The map from an open subset of the chart into an open piece of the slice has
exactly the two restricted metrics used in the signed rigidity theorem. -/
theorem closedRegularChart_open_pullback_to_open_slice {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) {t : ℝ} {n : ℕ} (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (W : Opens φ.Carrier) (V : Opens (SliceManifold F t n))
    (inside : ∀ x : W, φ.toSliceManifold ht hn x.val ∈ V) :
    let e (a : W) : V := ⟨φ.toSliceManifold ht hn a.val, inside _⟩
    ∃ he : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞ e,
      localPullMetric ((SliceManifold.metric F t n).restrictOpen V) e he =
        (φ.metric t).restrictOpen W := by
  intro e
  let G := SliceManifold.metric F t n
  let inc := (Subtype.val : W → φ.Carrier)
  let embed := φ.toSliceManifold ht hn
  let hw := isLocalDiffeomorph_subtype_val (I := 𝓡 φ.dim) W
  let hv := isLocalDiffeomorph_subtype_val (I := 𝓡 n) V
  let hemb := φ.isLocalDiffeomorph_toSliceManifold ht hn
  let comp := isLocalDiffeomorph_comp hemb hw
  have he : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞ e := by
    intro x
    have hc : Continuous e := (hemb.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
    exact isLocalDiffeomorphAt_of_comp_right hc.continuousAt (hv (e x)) (comp x)
  refine ⟨he, ?_⟩
  calc
    _ = localPullMetric (localPullMetric G (Subtype.val : V → _) hv) e he := by
      rw [localPullMetric_subtype_val]
    _ = localPullMetric G (embed ∘ inc) comp :=
      localPullMetric_comp G (Subtype.val : V → _) e hv he comp
    _ = localPullMetric (localPullMetric G embed hemb) inc hw :=
      (localPullMetric_comp G embed inc hemb hw comp).symm
    _ = _ := by rw [φ.localPullMetric_sliceMetric ht hn, localPullMetric_subtype_val]

/-- The map from the full open chart into an open piece of the slice has
exactly the two restricted metrics used in the signed rigidity theorem. -/
theorem closedRegularChart_pullback_to_open_slice {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) {t : ℝ} {n : ℕ} (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (V : Opens (SliceManifold F t n)) (inside : ∀ x, φ.toSliceManifold ht hn x ∈ V) :
    let W : Opens φ.Carrier := ⊤
    let e (a : W) : V := ⟨φ.toSliceManifold ht hn a.val, inside _⟩
    ∃ he : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞ e,
      localPullMetric ((SliceManifold.metric F t n).restrictOpen V) e he =
        (φ.metric t).restrictOpen W := by
  exact closedRegularChart_open_pullback_to_open_slice φ ht hn ⊤ V (fun x => inside x.val)

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The globally defined height has the same unit and affine identities on
the whole atlas slice for its actual restricted Riemannian metric. -/
theorem original_rigid_signed_height_on_atlas_slice
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ) (t : ℝ) (n : ℕ)
    (chart : ∀ i (ht : t ∈ interior (K i).lim.times) (_ : (K i).lim.Carrier),
      let φ := (K i).lim
      let f (p : φ.Carrier) := u (φ.toSpaceTime (p, ⟨t, interior_subset ht⟩))
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f ∧ ∀ p : (⊤ : Opens φ.Carrier),
        normGradSqFun ((φ.metric t).restrictOpen ⊤) (f ∘ Subtype.val) p = 1 ∧
        hessTensorAt ((φ.metric t).restrictOpen ⊤) (f ∘ Subtype.val) p = 0)
    [SigmaCompactSpace (P.originalAtlasSliceDomain σ K t n)] :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    let g := (SliceManifold.metric F t n).restrictOpen V
    let w (x : V) := u (x.val : F.regularPart)
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w ∧ ∀ x : V,
      normGradSqFun g w x = 1 ∧ hessTensorAt g w x = 0 ∧ laplacian (LeviCivita g) g w x = 0 := by
  intro F V g w
  have data (x : V) : ∃ i, ∃ ht : t ∈ interior (K i).lim.times, ∃ hd : (K i).lim.dim = n,
      ∃ p : (K i).lim.Carrier,
        (K i).lim.toSliceManifold ⟨interior_subset ht,
          mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩ hd p = x.val := by
    obtain ⟨i, h⟩ := mem_iUnion.mp x.property
    obtain ⟨ht, h⟩ := mem_iUnion.mp h
    obtain ⟨hd,p,hit⟩ := mem_iUnion.mp h
    exact ⟨i,ht,hd,p,hit⟩
  have inside (i : ι) (ht : t ∈ interior (K i).lim.times) (hd : (K i).lim.dim = n)
      (p : (K i).lim.Carrier) :
      (K i).lim.toSliceManifold ⟨interior_subset ht,mem_nhdsWithin_of_mem_nhds
        (mem_interior_iff_mem_nhds.mp ht)⟩ hd p ∈ V :=
    mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨hd,p,rfl⟩⟩⟩
  have sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w := by
    intro x
    obtain ⟨i,ht,hd,p,hit⟩ := data x
    let φ := (K i).lim
    let W : Opens φ.Carrier := ⊤
    let time : t ∈ φ.openTimes := ⟨interior_subset ht,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    let e (a : W) : V := ⟨φ.toSliceManifold time hd a.val, inside i ht hd _⟩
    let a : W := ⟨p,mem_univ _⟩
    obtain ⟨he,_⟩ := closedRegularChart_pullback_to_open_slice φ time hd V (inside i ht hd)
    have same : e a = x := Subtype.ext hit
    rw [← same]
    apply (he a).contMDiffAt_of_comp
    exact ((chart i ht p).1.comp contMDiff_subtype_val).contMDiffAt
  refine ⟨sm, ?_⟩
  intro x
  obtain ⟨i,ht,hd,p,hit⟩ := data x
  let φ := (K i).lim
  let W : Opens φ.Carrier := ⊤
  let time : t ∈ φ.openTimes := ⟨interior_subset ht,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  let e (a : W) : V := ⟨φ.toSliceManifold time hd a.val, inside i ht hd _⟩
  let a : W := ⟨p,mem_univ _⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 φ.dim) W.isOpen)
  obtain ⟨he,metric⟩ := closedRegularChart_pullback_to_open_slice φ time hd V (inside i ht hd)
  have push := closedLine_splitting_defects_localPull g e he ⟨w,sm⟩ a
  change localPullMetric g e he = (φ.metric t).restrictOpen W at metric
  change |normGradSqFun (localPullMetric g e he) (w ∘ e) a - 1| = |normGradSqFun g w (e a) - 1| ∧
    normSq0S (localPullMetric g e he) a 2 (hessTensorAt (localPullMetric g e he) (w ∘ e) a) =
      normSq0S g (e a) 2 (hessTensorAt g w (e a)) at push
  rw [metric] at push
  have rigid : normGradSqFun ((φ.metric t).restrictOpen W) (w ∘ e) a = 1 ∧
      hessTensorAt ((φ.metric t).restrictOpen W) (w ∘ e) a = 0 := (chart i ht p).2 a
  have same : e a = x := Subtype.ext hit
  rw [rigid.1, sub_self, abs_zero, rigid.2, (normSq0S_eq_zero_iff _ _ _ 0).2 rfl, same] at push
  have zero := (normSq0S_eq_zero_iff _ _ _ _).mp push.2.symm
  refine ⟨sub_eq_zero.mp (abs_eq_zero.mp push.1.symm),zero,?_⟩
  have trace := lap_eq_hess_on g isOpen_univ sm.contMDiffOn (mem_univ x)
  have null := metricTracePair0SAt_smul g (x := x) 0 (hessTensorAt g w x)
  rw [zero] at trace
  simp only [zero_smul, zero_mul] at null
  exact trace.trans null

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
