/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalSurvivorSliceHomothety
import RicciFlow.VolumeDichotomy.ClosedMetricHomothetyFromOpenRestrictions

/-! # Metric scaling on the entire original regular clock fibers -/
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

/-- On full regular fibers, the prescribed clock and endpoint law already imply that
the maximal integral curve reaches the target time. The vertical characteristic law
then gives the metric homothety on the whole given diffeomorphism. -/
theorem original_global_regular_fiber_pullback_metric
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H)
    (n : ℕ) (s t : ℝ) (hs : s < 0) (ht : t < 0) :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime F A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let V := P.originalAtlasSliceDomain σ K s n
    let V' := P.originalAtlasSliceDomain σ K t n
    ∀ (e : V → X) (_ : ∀ x, CoveredRegularSpacetime.nativePoint (e x) =
        (x.val : F.regularPart))
      (j : V' → X) (_ : ∀ x, CoveredRegularSpacetime.nativePoint (j x) =
        (x.val : F.regularPart))
      (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G)
      (Z : (x : X) → TangentSpace J x)
      (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
      (D : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ V')
      (_ : ∀ x, j (D x) = maximalIntegralCurve Z (e x) (t-s))
      (_ : ∀ (x : X) (v w : TangentSpace J x),
        mvfderiv J CoveredSpacetime.clock x v = 0 →
        mvfderiv J CoveredSpacetime.clock x w = 0 →
        ∀ r ∈ maximalIntegralCurveInterval Z x,
          let Ψ (y : X) := maximalIntegralCurve Z y r
          G.inner (Ψ x) (mfderiv J J Ψ x v) (mfderiv J J Ψ x w) =
            (-CoveredSpacetime.clock (Ψ x))/(-CoveredSpacetime.clock x) * G.inner x v w),
      Diffeomorph.pullbackMetricCross ((SliceManifold.metric F t n).restrictOpen V') D =
        scaleMetric ((-t) / (-s)) (div_pos (neg_pos.mpr ht) (neg_pos.mpr hs))
          ((SliceManifold.metric F s n).restrictOpen V) := by
  intro F A X J V V' e native j target G prod Z smooth D hit vertical
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  let clock := CoveredSpacetime.clock (A := RegularChart.toRegularPartChart '' A) (n := n)
  have initial (x : V) : clock (e x) = s :=
    (congrArg (fun z : F.regularPart => (z.val.time : ℝ)) (native x)).trans x.val.time_val
  have finalClock (x : V') : clock (j x) = t :=
    (congrArg (fun z : F.regularPart => (z.val.time : ℝ)) (target x)).trans x.val.time_val
  have alive (x : V) : t-s ∈ maximalIntegralCurveInterval Z (e x) := by
    by_contra missing
    have back := (hit x).trans (maximalIntegralCurve_eq_of_not_mem missing)
    have eq := (finalClock (D x)).symm.trans ((congrArg clock back).trans (initial x))
    have zero := zero_mem_maximalIntegralCurveInterval ((smooth.of_le (by simp)) (e x))
    exact missing ((sub_eq_zero.mpr eq).symm ▸ zero)
  let U : Opens V := ⊤
  let W : Opens V' := ⊤
  let d : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W :=
    { toFun := fun y => ⟨D y.val,Set.mem_univ _⟩
      invFun := fun y => ⟨D.symm y.val,Set.mem_univ _⟩
      left_inv := fun _ => Subtype.ext (D.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (D.apply_symm_apply _)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff W _).mp
        (D.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp
        (D.symm.contMDiff.comp contMDiff_subtype_val) }
  have localMetric := P.original_survivor_slice_pullback_metric σ K conc n s t hs ht e native j
    target G prod Z smooth U W d (fun y => alive y.val) (fun y => hit y.val) vertical
  apply pullback_metric_homothety_of_open_restrictions
  exact fun x => ⟨U,W,d,Set.mem_univ x,fun _ => rfl,localMetric⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
