/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Commutation of the regular heat kernel with two signed chart directions -/
noncomputable section
open Set TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
open ClosedNoncollapsedLimitPresentation
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- Heat applied to the earlier derivative of a compact test equals the
later signed derivative of the heat of that test, at every point of the later
open chart. Both integrals use the actual regular heat kernel and slice volume. -/
def RegularChartSignedHeatCommutation {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ ψ : F.RegularChart) {s d : ℝ} (hs : s ∈ φ.times) (hd : d ∈ ψ.times)
    (U : Opens φ.Carrier) (V : Opens ψ.Carrier) (u : φ.Carrier → ℝ) (v : ψ.Carrier → ℝ) : Prop :=
  let m := (φ.metric s).restrictOpen U
  let n := (ψ.metric d).restrictOpen V
  let k (x : V) (z : U) := F.regularPartHeatKernel (ψ.toSpaceTime (x.val,⟨d,hd⟩))
    (φ.toSpaceTime (z.val,⟨s,hs⟩))
  ∀ a : U → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ a → HasCompactSupport a →
    let T (x : V) := ∫ z in tsupport a, k x z * a z ∂regularChartOpenVolume φ s U
    ContMDiff (𝓡 ψ.dim) 𝓘(ℝ) ∞ T ∧ ∀ x : V,
      (∫ z in tsupport a, k x z * m.inner z (gradientFun m (u ∘ Subtype.val) z)
        (gradientFun m a z) ∂regularChartOpenVolume φ s U) =
          n.inner x (gradientFun n (v ∘ Subtype.val) x) (gradientFun n T x)

end RicciFlow.VolumeDichotomy
