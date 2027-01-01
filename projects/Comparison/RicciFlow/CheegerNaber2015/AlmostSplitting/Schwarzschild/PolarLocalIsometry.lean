/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarPairing
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Completeness
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The polar parametrization is a genuine local Riemannian isometry -/

noncomputable section

open Manifold Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

theorem diag_pos {m r z : ℝ} (hm : 0 < m) (hr : m < r) (hz : 0 < 1 - z ^ 2)
    (i : Fin 5) : 0 < diag m i r z := by
  have hr' := hm.trans hr
  fin_cases i <;> norm_num [diag] <;> positivity

theorem injective_mfderiv_chartMap {m : ℝ} (hm : 0 < m) (w : regular m) :
    Function.Injective (mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w) := by
  let D := mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D.toLinearMap)
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change Coordinates at v
  have h := metric_inner_chartMap hm w v v
  change (metric m hm).inner (chartMap m w) (D v) (D v) = _ at h
  change D v = 0 at hv
  rw [hv,map_zero] at h
  have hp (i : Fin 5) := diag_pos hm w.property.1 w.property.2 i
  have hn (i : Fin 5) : 0 ≤ diag m i (w.val 0) (w.val 2) * v i * v i := by
    rw [mul_assoc]; exact mul_nonneg (hp i).le (mul_self_nonneg _)
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h.symm
  change (v : Coordinates) = 0
  ext i
  have he := hh i (Finset.mem_univ i)
  change v i = 0
  rw [mul_assoc] at he
  exact (mul_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hp i).ne'))

theorem chartMap_isLocalDiffeomorph {m : ℝ} (hm : 0 < m) :
    IsLocalDiffeomorph 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) ∞ (chartMap m) := by
  intro w
  let D := mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w
  have hi := injective_mfderiv_chartMap hm w
  have he : Module.finrank ℝ (TangentSpace 𝓘(ℝ,Coordinates) w) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,Model) (chartMap m w)) := by
    change Module.finrank ℝ Coordinates = Module.finrank ℝ Model
    rw [model_finrank,finrank_euclideanSpace_fin]
  have hs :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := D.toLinearMap)).mp hi
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  exact Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ w) (contMDiff_chartMap hm).contMDiffOn ⟨A,rfl⟩

def polarMetric {m : ℝ} (hm : 0 < m) :=
  localPullMetric (metric m hm) (chartMap m) (chartMap_isLocalDiffeomorph hm)

theorem polarMetric_inner {m : ℝ} (hm : 0 < m) (w : regular m) (v u : Coordinates) :
    (polarMetric hm).inner w v u = ∑ i, diag m i (w.val 0) (w.val 2) * v i * u i :=
  (localPullMetric_inner _ _ _ w v u).trans (metric_inner_chartMap hm w v u)

end DifferentialGeometry.Schwarzschild.Polar
