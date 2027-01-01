/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.Submersion
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport

/-! The compact link inherits its smooth surface structure from the regular level at radius one. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The fixed unit angular inclusion, as a map to the regular part. -/
def unitSection (k : ℕ) (z : Z) : positiveRegion k Z :=
  ⟨annularCoordinates (((0 : EuclideanSpace ℝ (Fin k)), (1 : ℝ)), z), by
    rw [mem_positiveRegion_iff]
    simp [annularCoordinates]⟩

theorem levelParameters_unitSection (z : Z) :
    levelParameters (unitSection k z).val = ((0 : Axes), (1 : ℝ)) :=
  levelParameters_annularCoordinates _ z (by simp)

theorem continuous_unitSection : Continuous (unitSection (Z := Z) k) :=
  (continuous_annularCoordinates.comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The full regular level at horizontal coordinate zero and total squared radius one. -/
def unitFiberHomeomorph [CompactSpace Z] :
    Z ≃ₜ {x : positiveRegion k Z // levelParameters x.val = ((0 : Axes), (1 : ℝ))} := by
  let s := ((0 : Axes), (1 : ℝ))
  let f (z : Z) := (⟨unitSection k z, levelParameters_unitSection z⟩ :
    {x : positiveRegion k Z // levelParameters x.val = s})
  have hb := bijOn_annularCoordinates (Z := Z) {s} (by simp [s])
  have hi : Function.Injective f := by
    intro a b he
    have E : annularCoordinates (s, a) = annularCoordinates (s, b) :=
      congrArg (fun x : {x : positiveRegion k Z // levelParameters x.val = s} => x.val.val) he
    exact congrArg Prod.snd (hb.injOn (show (s, a) ∈ {s} ×ˢ univ from ⟨rfl, trivial⟩)
      (show (s, b) ∈ {s} ×ˢ univ from ⟨rfl, trivial⟩) E)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨z, hz⟩ := exists_annularDirection x.val
    rw [x.property] at hz
    exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
    (continuous_unitSection.subtype_mk _)

theorem unitFiberHomeomorph_apply [CompactSpace Z] (z : Z) :
    (unitFiberHomeomorph (k := k) z).val = unitSection k z := rfl

/-- The original angular link is a smooth two-dimensional manifold. The unit inclusion
is smooth with injective differential in the original distance atlas off the axis. -/
theorem exists_surface_atlas_of_model_charts [CompactSpace Z] (hn : n = k + 3)
    (A : ∀ p : positiveRegion k Z, RiemannianModelChart n (p : SplitCone k Z)) :
    letI := riemannianModelChartedSpace (fun p => (A p).onOpen _ p)
    ∃ S : ChartedSpace (Euc 2) Z, letI := S
      IsManifold (𝓡 2) ∞ Z ∧ ContMDiff (𝓡 2) (𝓡 n) ∞ (unitSection (Z := Z) k) ∧
      ∀ z : Z, Function.Injective (mfderiv (𝓡 2) (𝓡 n) (unitSection k) z) := by
  have : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp [hn]⟩
  let B := fun p => (A p).onOpen _ p
  let := riemannianModelChartedSpace B
  let := riemannianModelChartedSpace_isManifold B
  let f (q : positiveRegion k Z) := levelParameters q.val
  let s := ((0 : Axes), (1 : ℝ))
  have hf := contMDiff_positiveRegion_levelParameters A
  have sub (x : positiveRegion k Z) (_ : f x = s) :
      _root_.Manifold.IsSubmersionAtOfComplement (Euc 2) (𝓡 n) 𝓘(ℝ, Axes × ℝ) ∞ f x := by
    apply (Topology.Manifold.isSubmersionAtOfComplement_of_surjective_mfderiv f hf x
      (surjective_mfderiv_positiveRegion_levelParameters A x)).trans_F
    apply ContinuousLinearEquiv.ofFinrankEq
    simp [hn]
  let Y := {q : positiveRegion k Z // f q = s}
  let := Topology.Manifold.submersionFiberChartedSpace f s sub
  let := Topology.Manifold.submersionFiberIsManifold f s sub
  let e : Z ≃ₜ Y := unitFiberHomeomorph
  let S := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := Euc 2) e
  let := S
  let := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 2) (n := ∞) e
  let Φ := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 2) (n := ∞) e
  have hι := Topology.Manifold.contMDiff_submersionFiberInclusion f s sub
  refine ⟨S, inferInstance, hι.comp Φ.contMDiff, fun z => ?_⟩
  change Function.Injective (mfderiv (𝓡 2) (𝓡 n) (Subtype.val ∘ Φ) z)
  rw [mfderiv_comp z ((hι (Φ z)).mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) z)]
  apply Function.Injective.comp (Topology.Manifold.mfderiv_submersionFiberInclusion_injective
    f s sub (Φ z))
  exact ((Φ.isLocalDiffeomorph z).isInvertible_mfderiv (by simp)).injective

end Metric.SplitCone
