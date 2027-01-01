/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CocycleMapRefinementGauge
public import Smoothability.Topology.SpinRefinedNaturality
public import Smoothability.Topology.SpinRefinedGauge
/-! # Invariance of the constructed Spin obstruction under actual principal bundle maps. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability

/-- Equal original cocycles have equal constructed obstruction classes. -/
theorem manifoldSpinTransitionObstruction_congr
    (E : Type) {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [CompactSpace X]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
    (n : ℕ) [NeZero n]
    (g h : CechContinuousCochain (fun i => (U i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
    (hh : IsCechOneCocycle (fun i => (U i : Set X)) h) (heq : g = h) :
    manifoldSpinTransitionObstruction E U n g hg hU =
      manifoldSpinTransitionObstruction E U n h hh hU := by
  subst h
  rfl

/-- An actual continuous equivariant map over the identity preserves the original
singular Spin obstruction, even when the source and target use different open covers. -/
theorem manifoldSpinTransitionObstruction_eq_of_principalMap
    (E : Type) {X ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [CompactSpace X]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
    (V : κ → Opens X) (hV : ⋃ i, (V i : Set X) = Set.univ)
    (n : ℕ) [NeZero n]
    (g : CechContinuousCochain (fun i => (U i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
    (h : CechContinuousCochain (fun i => (V i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
    (hh : IsCechOneCocycle (fun i => (V i : Set X)) h)
    (F : C((cechCocycleBundleCore U g hg hU).TotalSpace,
      (cechCocycleBundleCore V h hh hV).TotalSpace))
    (hproj : ∀ p, (F p).proj = p.proj)
    (hact : ∀ p a, F (cechCocycleBundleRightTranslation U hU g hg a p) =
      cechCocycleBundleRightTranslation V hV h hh a (F p)) :
    manifoldSpinTransitionObstruction E U n g hg hU =
      manifoldSpinTransitionObstruction E V n h hh hV := by
  obtain ⟨W, r, s, hW, hr, hs, _⟩ := exists_contractible_common_refinement E U hU V hV
  let gW := cechCoveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
    (ContinuousMap.id X) r hr 1 g
  let hW' := cechCoveredPullback (fun i => (W i : Set X)) (fun i => (V i : Set X))
    (ContinuousMap.id X) s hs 1 h
  have hgW := hg.coveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
    (ContinuousMap.id X) r hr g
  have hhW := hh.coveredPullback (fun i => (W i : Set X)) (fun i => (V i : Set X))
    (ContinuousMap.id X) s hs h
  have hUg := manifoldSpinTransitionObstruction_natural E W U n
    (ContinuousMap.id X) r hr g hg E hW hU
  have hVh := manifoldSpinTransitionObstruction_natural E W V n
    (ContinuousMap.id X) s hs h hh E hW hV
  simp only [singularModuleCohomologyMap_id, LinearMap.id_apply] at hUg hVh
  let b := cechCocycleBundleMapRefinementGauge U hU g hg V hV h hh W r s hr hs F hproj
  have heq : hW' = cechGaugeTransform (fun i => (W i : Set X)) b gW :=
    cechCocycleBundleMapRefinementGauge_transform U hU g hg V hV h hh
      W r s hr hs F hproj hact
  have hG := manifoldSpinTransitionObstruction_gaugeTransform E W hW n gW hgW b
  have hC := manifoldSpinTransitionObstruction_congr E W hW n hW'
    (cechGaugeTransform (fun i => (W i : Set X)) b gW) hhW
    (hgW.gaugeTransform _ b gW) heq
  exact hUg.symm.trans ((hC.trans hG).symm.trans hVh)

end Smoothability
