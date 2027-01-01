/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.OriginalBall
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.LeftInverse

/-! # The metric and differential of an inverse branch of a full-rank harmonic tuple -/

noncomputable section
open Set Metric Manifold Filter Finset
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] {U : Set M} {g : SmoothRiemannianMetric (𝓡 n) M}
    {u : Fin n → M → ℝ} {θ : ℝ}
local notation "E" => Coordinates n
local notation "F" => euclideanTuple u

theorem isInvertible_mfderiv_tuple_of_weight (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u a) U) (hθ : 0 < θ)
    (hθ1 : θ < 1) {x : M} (hx : x ∈ U) (hq : HorizontalLift.goodWeight g u hθ x ≠ 0) :
    (mvfderiv (𝓡 n) F x).IsInvertible := by
  let D : E →L[ℝ] E := mvfderiv (𝓡 n) F x
  have hsur : Function.Surjective D := fun v => ⟨HorizontalLift.field g u hθ v x,
    HorizontalLift.mvfderiv_euclideanTuple_field_of_weight_ne_zero g u hU hu hθ hθ1 v hx hq⟩
  let hbij : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hsur, hsur⟩).toContinuousLinearEquiv
  exact ⟨hbij, rfl⟩

theorem mfderiv_inverseBranch_eq_field (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u a) U) (hθ : 0 < θ) (hθ1 : θ < 1)
    (φ : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) (hinv : (φ.symm : M → E) = F)
    {z : E} (hz : z ∈ φ.source) (hUφ : φ z ∈ U)
    (hq : HorizontalLift.goodWeight g u hθ (φ z) ≠ 0) (v : E) :
    mfderiv (𝓡 n) (𝓡 n) φ z v = HorizontalLift.field g u hθ v (φ z) := by
  obtain ⟨J, hJ⟩ := isInvertible_mfderiv_tuple_of_weight hU hu hθ hθ1 hUφ hq
  apply J.injective
  change J.toContinuousLinearMap _ = J.toContinuousLinearMap _
  rw [hJ]
  have hφ := (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have hF := ((HorizontalLift.contMDiffOn_euclideanTuple hu).contMDiffAt
    (hU.mem_nhds hUφ)).mdifferentiableAt (by simp)
  have hid : F ∘ φ =ᶠ[𝓝 z] id := by
    filter_upwards [φ.open_source.mem_nhds hz] with a ha
    exact hinv ▸ φ.left_inv ha
  have hcomp := (mfderiv_comp z hF hφ).symm.trans hid.mfderiv_eq
  rw [mfderiv_id] at hcomp
  exact (DFunLike.congr_fun hcomp v).trans
    (HorizontalLift.mvfderiv_euclideanTuple_field_of_weight_ne_zero g u hU hu hθ hθ1 v hUφ hq).symm

theorem coefficient_inverseBranch_eq (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u a) U) (hθ : 0 < θ) (hθ1 : θ < 1)
    (φ : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) (hinv : (φ.symm : M → E) = F)
    {z : E} (hz : z ∈ φ.source) (hUφ : φ z ∈ U)
    (hq : HorizontalLift.goodWeight g u hθ (φ z) ≠ 0) (i j : Fin n) :
    coefficient g φ i j z =
      HorizontalLift.component g u hθ (EuclideanSpace.single i 1) j (φ z) := by
  let e (a : Fin n) : E := EuclideanSpace.single a 1
  let X (a : Fin n) := HorizontalLift.field g u hθ (e a) (φ z)
  have hpair (a : Fin n) : g.inner (φ z) (gradFun g (u a) (φ z)) (X j) = e j a :=
    (inner_gradFun g (u a) _ _).trans
      (HorizontalLift.mfderiv_field_coord_of_weight_ne_zero g u hθ hθ1 (e j) hq a)
  change g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z (e i)) (mfderiv (𝓡 n) (𝓡 n) φ z (e j)) = _
  rw [mfderiv_inverseBranch_eq_field hU hu hθ hθ1 φ hinv hz hUφ hq,
    mfderiv_inverseBranch_eq_field hU hu hθ hθ1 φ hinv hz hUφ hq]
  change g.inner (φ z) (∑ a, HorizontalLift.component g u hθ (e i) a (φ z) •
    gradFun g (u a) (φ z)) (X j) = _
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, hpair]
  simp [e, mul_ite, eq_comm]

end DifferentialGeometry.HarmonicRadius
