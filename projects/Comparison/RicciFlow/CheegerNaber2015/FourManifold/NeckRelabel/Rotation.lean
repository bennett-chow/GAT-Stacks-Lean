/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckTheorem.Original
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Conjugacy

/-! Exact invariance of the Cartesian metric coefficients and their derivatives under
orthogonal relabeling of a quotient neck. -/
noncomputable section
open Set Metric Manifold Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "S" => sphere (0:V) 1
local notation "Forms" => V →L[ℝ] V →L[ℝ] ℝ
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- Orthogonal pullback is an exact linear isometry on the two-slot operator norm. -/
def rotateBilinearForms (O : V ≃ₗᵢ[ℝ] V) : Forms ≃ₗᵢ[ℝ] Forms where
  toFun B := B.bilinearComp (O : V →L[ℝ] V) (O : V →L[ℝ] V)
  invFun B := B.bilinearComp (O.symm : V →L[ℝ] V) (O.symm : V →L[ℝ] V)
  left_inv B := by ext u v; simp
  right_inv B := by ext u v; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' B := by simp [ContinuousLinearMap.bilinearComp]

theorem rotateBilinearForms_flat (O : V ≃ₗᵢ[ℝ] V) :
    rotateBilinearForms O cartesianFlatMetric = cartesianFlatMetric := by
  ext u v
  exact O.inner_map_map u v

/-- Orthogonal relabeling preserves the pulled-back metric error and derivative norm
at the corresponding points, when the parameter maps agree locally. -/
theorem norm_pullback_jets_of_rotation {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (O : V ≃ₗᵢ[ℝ] V)
    {f h : V → M} {x : V} {U : Set V} (hU : IsOpen U) (hx : O x ∈ U)
    (hs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ h U)
    (he : h ∘ O =ᶠ[𝓝 x] f) :
    let A := pullbackMetricCoefficients g f
    let B := pullbackMetricCoefficients g h
    ‖A x-cartesianFlatMetric‖ = ‖B (O x)-cartesianFlatMetric‖ ∧
      ‖fderiv ℝ A x‖ = ‖fderiv ℝ B (O x)‖ := by
  intro A B
  let R := rotateBilinearForms O
  let L : V →L[ℝ] V := O
  have hup : ∀ᶠ y in 𝓝 (O x), MDifferentiableAt (𝓡 4) (𝓡 4) h y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hEq : A =ᶠ[𝓝 x] R ∘ B ∘ L := by
    filter_upwards [he.eventuallyEq_nhds,O.continuous.continuousAt.eventually hup] with z hz hsm
    ext u v
    have hh := pullbackMetricCoefficients_fderiv_of_eventuallyEq g L.differentiableAt hsm hz u v
    rw [L.fderiv] at hh
    exact hh.symm
  refine ⟨?_,?_⟩
  · rw [hEq.eq_of_nhds]
    change ‖R (B (O x)) - cartesianFlatMetric‖ = _
    calc
      _ = ‖R (B (O x))-R cartesianFlatMetric‖ := by rw [show R cartesianFlatMetric = _ from
        rotateBilinearForms_flat O]
      _ = _ := by rw [← R.map_sub,R.norm_map]
  · have hB : DifferentiableAt ℝ B (O x) := by
      exact ((contDiffOn_pullback_metric_coefficients g hU hs).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [hEq.fderiv_eq]
    let T : Forms →L[ℝ] Forms := R
    change ‖fderiv ℝ (T ∘ B ∘ L) x‖ = _
    have hd : DifferentiableAt ℝ B (L x) := hB
    rw [fderiv_comp x T.differentiableAt (hd.comp x L.differentiableAt),
      fderiv_comp x hd L.differentiableAt,L.fderiv,T.fderiv]
    exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp R _).trans
      (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ O)

end DifferentialGeometry.FourManifold
