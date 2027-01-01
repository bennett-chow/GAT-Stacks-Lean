/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinThomCoefficient
public import Smoothability.Topology.TangentThomWuCoefficient

/-! # The original tangent Wu class equals the actual transition Spin obstruction

Both classes are coefficients of the same original tangent Thom square. The
proved finite-cover projection-cup injection therefore identifies them. The
smooth model with corners and the original tangent bundle are unchanged; the
given real four-manifold atlas supplies the actual transition obstruction.
The result applies to every normalized original tangent chart family, including
different metrics, orientations, and covers. No relative forgetful map is cancelled.
-/

public section
noncomputable section

open Bundle CategoryTheory TauCeti DifferentialGeometry.Topology IndexTheory.Donaldson
open TopologicalSpace
open scoped Manifold ContDiff

namespace Smoothability

open OrientedMetricBundleChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace Model4 M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
  {P : ∀ x : M, QuadraticForm ℝ (TangentSpace I x)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin 4)}
  {ι : Type} (U : ι → Opens M) (hU : ⋃ i, (U i : Set M) = Set.univ)
  (e : ι → OrientedMetricBundleChart F (TangentSpace I : M → Type) P o)
  (he : ∀ i, (U i : Set M) ⊆ (e i).chart.baseSet)

/-- For any normalized original tangent charts, the independently defined
cohomological Wu class is the actual singular obstruction of their SO transitions.
Rank four supplies finite dimensionality; no coefficient comparison is a premise. -/
theorem cohomologicalWuTwo_eq_tangentSpinTransitionObstruction
    (hF : Module.finrank ℝ F = 4)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    cohomologicalWuTwo u hu =
      manifoldSpinTransitionObstruction Model4 U 4
        (OrientedMetricBundleChart.transitionCochain U e he)
        (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) hU := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  apply (relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace
    F (TangentSpace I : M → Type) hF
    (modTwoThomClass F (TangentSpace I : M → Type))
    (isThomClass_modTwoThomClass F (TangentSpace I : M → Type)) 2 (by decide)).injective
  exact (relativeSqTwoFour_modTwoTangentThomClass_eq_cup_wu I M hF u hu).symm.trans
    (relativeSqTwoFour_modTwoThomClass_eq_cup_manifoldSpinTransitionObstruction
      Model4 U hU e he hF)

/-- Actual tangent transition obstructions are independent of the normalized
metric, orientation, chart family, and cover. A fundamental class is obtained
internally, and no compatibility between the two chart families is assumed. -/
theorem tangentSpinTransitionObstruction_independent
    {P' : ∀ x : M, QuadraticForm ℝ (TangentSpace I x)}
    {o' : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin 4)}
    {κ : Type} (V : κ → Opens M) (hV : ⋃ j, (V j : Set M) = Set.univ)
    (d : κ → OrientedMetricBundleChart F (TangentSpace I : M → Type) P' o')
    (hd : ∀ j, (V j : Set M) ⊆ (d j).chart.baseSet)
    (hF : Module.finrank ℝ F = 4) :
    manifoldSpinTransitionObstruction Model4 U 4
        (OrientedMetricBundleChart.transitionCochain U e he)
        (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) hU =
      manifoldSpinTransitionObstruction Model4 V 4
        (OrientedMetricBundleChart.transitionCochain V d hd)
        (OrientedMetricBundleChart.transitionCochain_isCocycle V d hd) hV := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 M
  exact (cohomologicalWuTwo_eq_tangentSpinTransitionObstruction
    I M U hU e he hF u hu).symm.trans
      (cohomologicalWuTwo_eq_tangentSpinTransitionObstruction
        I M V hV d hd hF u hu)

end Smoothability
