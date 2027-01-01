/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.SurfaceAtlas
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport

/-! The compact link inherits its smooth angular structure from the regular level at radius one. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {k n d : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The original angular link is a smooth manifold of dimension d. The unit inclusion
is smooth with injective differential in the original distance atlas off the axis. -/
theorem exists_angular_atlas_of_model_charts [CompactSpace Z] (hn : n = k + d + 1)
    (A : ∀ p : positiveRegion k Z, RiemannianModelChart n (p : SplitCone k Z)) :
    letI := riemannianModelChartedSpace (fun p => (A p).onOpen _ p)
    ∃ S : ChartedSpace (Euc d) Z, letI := S
      IsManifold (𝓡 d) ∞ Z ∧ ContMDiff (𝓡 d) (𝓡 n) ∞ (unitSection (Z := Z) k) ∧
      ∀ z : Z, Function.Injective (mfderiv (𝓡 d) (𝓡 n) (unitSection k) z) := by
  have : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp [hn]⟩
  let B := fun p => (A p).onOpen _ p
  let := riemannianModelChartedSpace B
  let := riemannianModelChartedSpace_isManifold B
  let f (q : positiveRegion k Z) := levelParameters q.val
  let s := ((0 : Axes), (1 : ℝ))
  have hf := contMDiff_positiveRegion_levelParameters A
  have sub (x : positiveRegion k Z) (_ : f x = s) :
      _root_.Manifold.IsSubmersionAtOfComplement (Euc d) (𝓡 n) 𝓘(ℝ, Axes × ℝ) ∞ f x := by
    apply (Topology.Manifold.isSubmersionAtOfComplement_of_surjective_mfderiv f hf x
      (surjective_mfderiv_positiveRegion_levelParameters A x)).trans_F
    apply ContinuousLinearEquiv.ofFinrankEq
    simp [hn]
  let Y := {q : positiveRegion k Z // f q = s}
  let := Topology.Manifold.submersionFiberChartedSpace f s sub
  let := Topology.Manifold.submersionFiberIsManifold f s sub
  let e : Z ≃ₜ Y := unitFiberHomeomorph
  let S := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := Euc d) e
  let := S
  let := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 d) (n := ∞) e
  let Φ := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 d) (n := ∞) e
  have hι := Topology.Manifold.contMDiff_submersionFiberInclusion f s sub
  refine ⟨S, inferInstance, hι.comp Φ.contMDiff, fun z => ?_⟩
  change Function.Injective (mfderiv (𝓡 d) (𝓡 n) (Subtype.val ∘ Φ) z)
  rw [mfderiv_comp z ((hι (Φ z)).mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) z)]
  apply Function.Injective.comp (Topology.Manifold.mfderiv_submersionFiberInclusion_injective
    f s sub (Φ z))
  exact ((Φ.isLocalDiffeomorph z).isInvertible_mfderiv (by simp)).injective

end Metric.SplitCone
