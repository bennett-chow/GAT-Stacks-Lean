/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalSurvivorFiberMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalSurvivingSliceDiffeomorph
import RicciFlow.VolumeDichotomy.ClosedDistinguishedTransportOnEmbeddedSurvivingSlices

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

set_option maxHeartbeats 1700000 in
-- The original flow and both dependent native fiber models expand in this comparison.
set_option backward.isDefEq.respectTransparency false in
/-- The actual surviving slice diffeomorphism inherits its native metric
homothety from the vertical spacetime law. The alive condition is retained. -/
theorem original_survivor_slice_pullback_metric
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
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
      (U : Opens V) (W : Opens V') (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W)
      (_ : ∀ x : U, t-s ∈ maximalIntegralCurveInterval Z (e x.val))
      (_ : ∀ x : U, j (D x).val = maximalIntegralCurve Z (e x.val) (t-s))
      (_ : ∀ (x : X) (v w : TangentSpace J x),
        mvfderiv J CoveredSpacetime.clock x v = 0 →
        mvfderiv J CoveredSpacetime.clock x w = 0 →
        ∀ r ∈ maximalIntegralCurveInterval Z x,
          let Ψ (y : X) := maximalIntegralCurve Z y r
          G.inner (Ψ x) (mfderiv J J Ψ x v) (mfderiv J J Ψ x w) =
            (-CoveredSpacetime.clock (Ψ x))/(-CoveredSpacetime.clock x) * G.inner x v w),
      let gs := ((SliceManifold.metric F s n).restrictOpen V).restrictOpen U
      let gt := ((SliceManifold.metric F t n).restrictOpen V').restrictOpen W
      Diffeomorph.pullbackMetricCross gt D =
        scaleMetric ((-t)/(-s)) (div_pos (neg_pos.mpr ht) (neg_pos.mpr hs)) gs := by
  intro F A X J V V' e native j native' G product Z smooth U W D alive endpoint scaling gs gt
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have se := P.original_clock_fiber_inclusion_contMDiff σ K conc s n e native
  have sj := P.original_clock_fiber_inclusion_contMDiff σ K conc t n j native'
  let i := e ∘ (Subtype.val : U → V)
  let k := j ∘ (Subtype.val : W → V')
  have si : ContMDiff (𝓡 n) J ∞ i := se.comp contMDiff_subtype_val
  have sk : ContMDiff (𝓡 n) J ∞ k := sj.comp contMDiff_subtype_val
  have mi (x : U) (v w : TangentSpace (𝓡 n) x) :
      G.inner (i x) (mfderiv (𝓡 n) J i x v) (mfderiv (𝓡 n) J i x w) = gs.inner x v w := by
    dsimp only [i]
    rw [mfderiv_comp x ((se _).mdifferentiableAt (by simp))
      (DifferentialGeometry.hasMFDerivAt_subtype_val U x).mdifferentiableAt,
      mfderiv_subtype_val]
    exact P.original_clock_fiber_inclusion_inner σ K conc s n G product e native x.val v w
  have mk (x : W) (v w : TangentSpace (𝓡 n) x) :
      G.inner (k x) (mfderiv (𝓡 n) J k x v) (mfderiv (𝓡 n) J k x w) = gt.inner x v w := by
    dsimp only [k]
    rw [mfderiv_comp x ((sj _).mdifferentiableAt (by simp))
      (DifferentialGeometry.hasMFDerivAt_subtype_val W x).mdifferentiableAt,
      mfderiv_subtype_val]
    exact P.original_clock_fiber_inclusion_inner σ K conc t n G product j native' x.val v w
  have cs (x : U) : CoveredSpacetime.clock (i x) = s :=
    (congrArg (fun p : F.regularPart => (p.val.time : ℝ)) (native x.val)).trans
      x.val.val.time_val
  have ct (x : W) : CoveredSpacetime.clock (k x) = t :=
    (congrArg (fun p : F.regularPart => (p.val.time : ℝ)) (native' x.val)).trans
      x.val.val.time_val
  have sclock := CoveredRegularSpacetime.contMDiff_clock (A := A) (n := n) conc
  have vertical (x : U) (v : TangentSpace (𝓡 n) x) :
      mvfderiv J CoveredSpacetime.clock (i x) (mfderiv (𝓡 n) J i x v) = 0 := by
    have constant : CoveredSpacetime.clock ∘ i = fun _ => s := funext cs
    have derivative := congrArg (fun f => mfderiv (𝓡 n) 𝓘(ℝ) f x v) constant
    rw [mfderiv_comp x ((sclock _).mdifferentiableAt (by simp))
      ((si x).mdifferentiableAt (by simp)),mfderiv_const] at derivative
    exact derivative
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner,scaleMetric_inner]
  let Ψ (y : X) := maximalIntegralCurve Z y (t-s)
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain (smooth.of_le (by simp))
  have joint := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) smooth
  have sp : ContMDiffAt J J ∞ Ψ (i x) := by
    have loc := joint.contMDiffAt (op.mem_nhds
      (show (i x,t-s) ∈ TauCeti.maximalIntegralCurveFlowDomain Z from alive x))
    exact loc.comp (i x) ((contMDiff_id.prodMk contMDiff_const).contMDiffAt)
  have same : k ∘ D = Ψ ∘ i := funext endpoint
  have chain (v : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) J k (D x) (mfderiv (𝓡 n) (𝓡 n) D x v) =
        mfderiv J J Ψ (i x) (mfderiv (𝓡 n) J i x v) := by
    have derivative := congrArg (fun f => mfderiv (𝓡 n) J f x v) same
    rw [mfderiv_comp x ((sk _).mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_comp x (sp.mdifferentiableAt (by simp))
      ((si x).mdifferentiableAt (by simp))] at derivative
    exact derivative
  have hit : k (D x) = Ψ (i x) := endpoint x
  rw [← mk,chain,chain,hit]
  have metric := scaling (i x) (mfderiv (𝓡 n) J i x v) (mfderiv (𝓡 n) J i x w)
    (vertical x v) (vertical x w) (t-s) (alive x)
  change G.inner (Ψ (i x)) _ _ = _ at metric
  have endclock : CoveredSpacetime.clock (Ψ (i x)) = t :=
    (congrArg CoveredSpacetime.clock hit.symm).trans (ct (D x))
  rw [endclock,cs,mi] at metric
  exact metric

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
