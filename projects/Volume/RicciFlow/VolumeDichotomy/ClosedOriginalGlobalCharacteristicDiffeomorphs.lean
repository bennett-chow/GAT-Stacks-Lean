/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSurvivingSliceDiffeomorph

/-! # Coherent characteristic diffeomorphisms of entire regular slices -/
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

/-- If every point in each original clock fiber reaches every prescribed time, the
physical endpoint maps are smooth bijections of the entire regular fibers. They obey
the composition law on the same embeddings even for three times in arbitrary order. -/
theorem original_coherent_characteristic_diffeomorphs_of_pointwise_survival
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (n : ℕ) (T : Set ℝ) :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime F A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let V (s : T) := P.originalAtlasSliceDomain σ K s n
    ∀ (e : (s : T) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (e s x) = (x.val : F.regularPart))
      (_ : ∀ s, range (e s) = {z | CoveredSpacetime.clock z = s})
      (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle J X)))
      (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
      (_ : ∀ (s t : T) (x : V s), (t : ℝ) - s ∈ maximalIntegralCurveInterval Z (e s x)),
      ∃ D : (s t : T) → V s ≃ₘ⟮𝓡 n, 𝓡 n⟯ V t,
        (∀ s t x, e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ)-s)) ∧
        ∀ r s t x, D s t (D r s x) = D r t x := by
  intro F A X J V e native fiber Z smooth unit alive
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have partialMaps := P.original_surviving_slice_diffeomorph σ K conc n T
    e native fiber Z smooth unit
  choose U W partialD src dst hit _ using partialMaps
  let incl (s t : T) (x : V s) : U s t := ⟨x,(src s t x).mpr (alive s t x)⟩
  let back (s t : T) (y : V t) : W s t := ⟨y,(dst s t y).mpr (alive t s y)⟩
  let D (s t : T) : V s ≃ₘ⟮𝓡 n, 𝓡 n⟯ V t :=
    { toFun := fun x => (partialD s t (incl s t x)).val
      invFun := fun y => ((partialD s t).symm (back s t y)).val
      left_inv := fun x => congrArg Subtype.val ((partialD s t).symm_apply_apply (incl s t x))
      right_inv := fun y => congrArg Subtype.val ((partialD s t).apply_symm_apply (back s t y))
      contMDiff_toFun := contMDiff_subtype_val.comp ((partialD s t).contMDiff.comp
        ((ContMDiff.subtypeVal_comp_iff (U s t) (incl s t)).mp contMDiff_id))
      contMDiff_invFun := contMDiff_subtype_val.comp ((partialD s t).symm.contMDiff.comp
        ((ContMDiff.subtypeVal_comp_iff (W s t) (back s t)).mp contMDiff_id)) }
  have endpoint (s t : T) (x : V s) :
      e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ)-s) := hit s t (incl s t x)
  refine ⟨D,endpoint,?_⟩
  intro r s t x
  apply Subtype.ext
  apply SliceManifold.val_injective
  rw [← native t, ← native t]
  apply congrArg CoveredRegularSpacetime.nativePoint
  rw [endpoint, endpoint, endpoint]
  have sum : ((s : ℝ)-r)+(t-s) = (t : ℝ)-r := by ring
  have both := sum.symm ▸ alive r t x
  exact (TauCeti.maximalIntegralCurve_add (smooth.of_le (by simp)) (alive r s x) both).symm.trans
    (congrArg (maximalIntegralCurve Z (e r x)) sum)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
