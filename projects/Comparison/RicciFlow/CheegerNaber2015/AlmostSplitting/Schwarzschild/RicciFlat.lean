/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.NativeRicci
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarDensity
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound

/-! # Global Ricci flatness of the complete Schwarzschild example -/

noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild

private def constantModelSection (u : Model) :
    ContMDiffSection 𝓘(ℝ, Model) Model ∞ (TangentSpace 𝓘(ℝ, Model) : Model → Type _) :=
  ⟨fun _ => u,contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩

/-- The intrinsic Ricci tensor vanishes at all points of the smooth metric,
including the bolt and both polar axes. -/
theorem ricciTensor_eq_zero {m : ℝ} (hm : 0 < m) (p : chartDomain)
    (u v : TangentSpace 𝓘(ℝ, Model) p) : ricciTensor (metric m hm) p u v = 0 := by
  let U := restrictOpenTangentField (I := 𝓘(ℝ, Model)) chartDomain (constantModelSection u)
  let V := restrictOpenTangentField (I := 𝓘(ℝ, Model)) chartDomain (constantModelSection v)
  let f (x : chartDomain) := ricciTensor (metric m hm) x (U x) (V x)
  have h : Continuous f := (ricciTensor_pairing_contMDiff _ (contMDiff_restrictOpen_section
    chartDomain (constantModelSection u)) (contMDiff_restrictOpen_section
    chartDomain (constantModelSection v))).continuous
  have he : f = fun _ => 0 := (Polar.denseRange_chartMap hm).equalizer h continuous_const
    (funext (fun w => Polar.ricciTensor_chartMap hm w _ _))
  have hp := congrFun he p
  change ricciTensor (metric m hm) p (U p) (V p) = 0 at hp
  have hU : U p = u := (restrictOpenTangentField_apply (I := 𝓘(ℝ, Model)) chartDomain
    (constantModelSection u) p).trans rfl
  have hV : V p = v := (restrictOpenTangentField_apply (I := 𝓘(ℝ, Model)) chartDomain
    (constantModelSection v) p).trans rfl
  rwa [hU,hV] at hp

/-- The curvature lower bound required by the unrestricted almost-splitting lemma. -/
theorem ricciBoundedBelow_metric {m κ : ℝ} (hm : 0 < m) (hκ : κ ≤ 0) :
    RicciBoundedBelow (metric m hm) κ := by
  intro p v
  rw [ricciTensor_eq_zero hm]
  exact mul_nonpos_of_nonpos_of_nonneg hκ (metric_inner_self_nonneg _ p v)

end DifferentialGeometry.Schwarzschild
