/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalClockFiberSmoothness
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristic

/-! # The native metric on the actual embedded original time fiber -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option backward.isDefEq.respectTransparency false in
/-- The given physical fiber inclusion pulls the time-product metric back to
exactly the native slice metric, without replacing either embedding or chart. -/
theorem original_clock_fiber_inclusion_inner
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (t : ℝ) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let V := P.originalAtlasSliceDomain σ K t n
    let J := coveredSpacetimeModel n
    let X := CoveredRegularSpacetime F A n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    ∀ (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G)
      (e : V → X) (_ : ∀ x, CoveredRegularSpacetime.nativePoint (e x) =
        (x.val : F.regularPart)) (x : V) (v w : TangentSpace (𝓡 n) x),
      G.inner (e x) (mfderiv (𝓡 n) J e x v) (mfderiv (𝓡 n) J e x w) =
        ((SliceManifold.metric F t n).restrictOpen V).inner x v w := by
  intro F A V J X G product e native x v w
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have smooth := P.original_clock_fiber_inclusion_contMDiff σ K conc t n e native
  obtain ⟨i,hn,u,b,a,ut,chart,rfl,eq⟩ :=
    P.original_clock_fiber_product_chart σ K t n e native x
  let φ := (K i).lim
  let JJ := (𝓘(ℝ)).prod (𝓡 φ.dim)
  let χ := φ.toCoveredRegularSpacetime (A := A) (mem_range_self i) hn
  let inc (y : φ.Carrier) := (u,y)
  have sc : ContMDiff (𝓡 φ.dim) JJ ∞ inc := contMDiff_const.prodMk contMDiff_id
  let : Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier) := ⟨(u,a)⟩
  let D := φ.coveredRegularPartialDiffeomorph (A := A) conc (mem_range_self i) hn
  have sch : ContMDiffAt JJ J ∞ χ (u,a) :=
    D.contMDiffOn_toFun.contMDiffAt (D.open_source.mem_nhds (mem_univ (u,a)))
  have chain (v : TangentSpace (𝓡 φ.dim) a) :
      mfderiv (𝓡 n) J e (b a) (mfderiv (𝓡 φ.dim) (𝓡 n) b a v) =
        mfderiv JJ J χ (u,a) (0,v) := by
    have same : e ∘ b = χ ∘ inc := funext eq
    have eqD := congrArg (fun f => mfderiv (𝓡 φ.dim) J f a v) same
    rw [mfderiv_comp a ((smooth _).mdifferentiableAt (by simp))
      ((chart a).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp a (sch.mdifferentiableAt (by simp))
      ((sc a).mdifferentiableAt (by simp))] at eqD
    have derivative : mfderiv (𝓡 φ.dim) JJ inc a v = (0,v) := by
      have pair := mfderiv_prodMk (I := 𝓡 φ.dim) (I' := 𝓘(ℝ)) (I'' := 𝓡 φ.dim)
        (f := fun _ : φ.Carrier => u) (g := fun y : φ.Carrier => y)
        (x := a) mdifferentiableAt_const mdifferentiableAt_id
      have dc : mfderiv (𝓡 φ.dim) 𝓘(ℝ) (fun _ : φ.Carrier => u) a = 0 :=
        mfderiv_const
      have di : mfderiv (𝓡 φ.dim) (𝓡 φ.dim) (fun y : φ.Carrier => y) a =
          ContinuousLinearMap.id ℝ (TangentSpace (𝓡 φ.dim) a) := mfderiv_id
      rw [dc,di] at pair
      exact congrArg (fun L => L v) pair
    exact eqD.trans (congrArg (mfderiv JJ J χ (u,a)) derivative)
  have surj : Function.Surjective (mfderiv (𝓡 φ.dim) (𝓡 n) b a) := by
    exact ((chart a).isInvertible_mfderiv (by simp)).surjective
  obtain ⟨v,rfl⟩ := surj v
  obtain ⟨w,rfl⟩ := surj w
  rw [chain,chain,eq a]
  have ambient := product φ.toRegularPartChart
    (mem_image_of_mem _ (mem_range_self i : φ ∈ A)) hn (u,a) (0,v) (0,w)
  change G.inner (χ (u,a)) (mfderiv JJ J χ (u,a) (0,v))
    (mfderiv JJ J χ (u,a) (0,w)) = 0 * 0 + (φ.metric (u : ℝ)).inner a v w at ambient
  rw [ambient]
  simp only [zero_mul,zero_add]
  have ht : t ∈ φ.openTimes := ut ▸ interior_subset u.property
  have slice (y : φ.Carrier) : (b y).val = φ.toSliceManifold ht hn y := by
    apply SliceManifold.val_injective
    apply Subtype.ext
    have identity := congrArg (fun z => (CoveredRegularSpacetime.nativePoint z : F.SpaceTime))
      (eq y)
    rw [native] at identity
    change ((b y).val.val : F.SpaceTime) =
      φ.toSpaceTime (y,⟨(u : ℝ),(interior_subset u.property).1⟩) at identity
    change ((b y).val.val : F.SpaceTime) = φ.toSpaceTime (y,⟨t,ht.1⟩)
    simpa only [ut] using identity
  have eqb : (Subtype.val : V → SliceManifold F t n) ∘ b = φ.toSliceManifold ht hn :=
    funext slice
  have nativeMetric := φ.inner_sliceMetric_toSliceManifold ht hn a v w
  rw [← eqb,mfderiv_comp a (DifferentialGeometry.hasMFDerivAt_subtype_val V (b a)).mdifferentiableAt
    ((chart a).contMDiffAt.mdifferentiableAt (by simp)),mfderiv_subtype_val] at nativeMetric
  change (SliceManifold.metric F t n).inner (b a).val
    (mfderiv (𝓡 φ.dim) (𝓡 n) b a v) (mfderiv (𝓡 φ.dim) (𝓡 n) b a w) =
      (φ.metric t).inner a v w at nativeMetric
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  simpa only [ut] using nativeMetric.symm


end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
