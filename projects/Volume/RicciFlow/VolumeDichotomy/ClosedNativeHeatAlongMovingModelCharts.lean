/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalSurvivingSliceDiffeomorph

/-! # Joint smoothness of native observables in moving regular coordinates -/
noncomputable section
open Set Filter Function Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal

universe u
namespace RicciFlow.VolumeDichotomy

set_option backward.isDefEq.respectTransparency false in
/-- A spacetime observable smooth near a point in one of the prescribed native charts
is smooth at the corresponding point of the covered spacetime. -/
theorem covered_native_observable_contMDiffAt {I : Set ℝ} (F : MetricFlow.{u} I)
    {A : Set F.RegularChart} {n : ℕ} {H : ℝ≥0} (conc : F.IsHConcentrated H)
    (u : F.SpaceTime → ℝ) (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier)
    (smooth : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (pullFun φ id u) ((p.1 : ℝ), p.2)) :
    ContMDiffAt (coveredSpacetimeModel n) 𝓘(ℝ) ∞
      (fun x : CoveredRegularSpacetime F A n => u (CoveredRegularSpacetime.nativePoint x).val)
      (φ.toCoveredRegularSpacetime hφ hn p) := by
  apply φ.toRegularPartChart.contMDiffAt_of_comp_toCoveredSpacetime
    (A := RegularChart.toRegularPartChart '' A) (by
      rintro _ ⟨ψ, _, rfl⟩ _ ⟨χ, _, rfl⟩
      exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
        conc.transitionsTimeIndependent χ) (mem_image_of_mem _ hφ) hn
  let g (q : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier) := ((q.1 : ℝ),q.2)
  have regular : ContMDiff ((𝓘(ℝ)).prod (𝓡 φ.dim)) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ g :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  apply (smooth.comp p (regular p)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro q
  have adm : (q.1 : ℝ) ∈ φ.times := (interior_subset q.1.property).1
  change u (φ.toSpaceTime (q.2,⟨q.1,adm⟩)) = pullFun φ id u (g q)
  simp only [g,SmoothConvergence.pullFun,dite_eq_left adm,id_eq]

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Start on an original clock fiber, vary both the initial position and the
physical time, and evaluate the observable on the actual maximal trajectory.
A single regular chart at the endpoint supplies joint smoothness of this
pullback on the surviving flow domain. -/
theorem original_observable_smooth_in_moving_fiber_coordinates
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (n : ℕ) (s : ℝ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime F A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let V := P.originalAtlasSliceDomain σ K s n
    ∀ (e : V → X) (_ : ∀ y, CoveredRegularSpacetime.nativePoint (e y) = (y.val : F.regularPart))
      (Z : (x : X) → TangentSpace J x)
      (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
      (k : M → V) (x : M) (_ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ k x)
      (t : ℝ) (_ : t-s ∈ maximalIntegralCurveInterval Z (e (k x)))
      (i : ι) (hn : (K i).lim.dim = n)
      (p : (K i).lim.toRegularPartChart.interiorTimeDomain × (K i).lim.Carrier)
      (_ : maximalIntegralCurve Z (e (k x)) (t-s) =
        (K i).lim.toCoveredRegularSpacetime (mem_range_self i) hn p) (u : F.SpaceTime → ℝ),
      ContMDiffAt ((𝓘(ℝ)).prod (𝓡 (K i).lim.dim)) 𝓘(ℝ) ∞
        (pullFun (K i).lim id u) ((p.1 : ℝ), p.2) →
      ContMDiffAt ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun q : ℝ × M =>
        u (CoveredRegularSpacetime.nativePoint
          (maximalIntegralCurve Z (e (k q.2)) (q.1-s))).val) (t,x) := by
  intro F A X J V e native Z field k x sk t alive i hn p hit u obs
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have em := P.original_clock_fiber_inclusion_contMDiff σ K conc s n e native
  let lift (q : ℝ × M) := (e (k q.2),q.1-s)
  have regular : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 n)) (J.prod 𝓘(ℝ)) ∞ lift (t,x) :=
    ((em (k x)).comp (t,x) (sk.comp (t,x) contMDiffAt_snd)).prodMk
      (contMDiffAt_fst.sub contMDiffAt_const)
  have joint := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) field
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain (field.of_le (by simp))
  have domain : lift (t,x) ∈ TauCeti.maximalIntegralCurveFlowDomain Z := alive
  have nativeObs := covered_native_observable_contMDiffAt F conc u (K i).lim
    (A := A) (mem_range_self i) hn p obs
  rw [← hit] at nativeObs
  let move (q : ℝ × M) := maximalIntegralCurve Z (e (k q.2)) (q.1 - s)
  have path : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 n)) J ∞ move (t,x) :=
    (joint.contMDiffAt (op.mem_nhds domain)).comp (t,x) regular
  have result := nativeObs.comp (t,x) path
  exact result

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
