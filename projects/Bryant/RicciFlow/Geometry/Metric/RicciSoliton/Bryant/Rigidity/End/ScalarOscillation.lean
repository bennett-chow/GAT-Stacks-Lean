/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.NormalChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailEstimates

/-! # Angular scalar curvature oscillation in the normal-flow chart

The sole angular estimate in the main theorem is a zeroth-order derivative along
each of the six standard angular rotations. Integrating on two round sectors gives
a uniform difference from the reference ray. Exterior interpolation supplies all jets.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Scalar curvature as a function of Cartesian potential coordinates on the end. -/
def chartScalar (C : NormalEndChart g f) (x : Euc 4) := metricScalarAt g (C.chart x)

/-- Smoothness in the actual exterior chart. -/
theorem chartScalar_smoothAt (C : NormalEndChart g f) {x : Euc 4} (hx : C.start < ‖x‖) :
    ContDiffAt ℝ ∞ C.chartScalar x := by
  have hs : x ∈ C.chart.source := by rwa [C.source_eq]
  exact ((metricScalar_smooth g).contMDiffAt.comp x
    (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hs))).contDiffAt

/-- The reference-ray subtraction is smooth wherever the angular coordinates are regular. -/
theorem scalar_angular_difference_smooth (C : NormalEndChart g f) :
    ContDiffOn ℝ ∞ (fun x => C.chartScalar x - C.rayScalar ‖x‖) {x | C.start < ‖x‖} := by
  intro x hx
  have h : x ≠ 0 := norm_ne_zero_iff.mp (C.start_pos.trans hx).ne'
  have hy : C.start < ‖‖x‖ • north‖ := by simpa [norm_smul] using hx
  exact ((C.chartScalar_smoothAt hx).sub ((C.chartScalar_smoothAt hy).comp x
    ((contDiffAt_norm ℝ h).smul_const north))).contDiffWithinAt

/-- A uniform bound on the six infinitesimal rotations gives scalar oscillation on a
fixed sphere. The single numerical constant in this dimension is `16π`. -/
theorem scalar_oscillation_on_level (C : NormalEndChart g f) {s δ : ℝ}
    (hs : C.start < s) (hδ : 0 ≤ δ)
    (hrot : ∀ i j : Fin 4, i < j → ∀ x : Euc 4, ‖x‖ = s →
      ‖fderiv ℝ C.chartScalar x (planeGenerator
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) x)‖ ≤ δ)
    (θ : Euc 4) (hθ : ‖θ‖ = 1) : ‖C.chartScalar (s • θ) - C.rayScalar s‖ ≤
      Real.pi * (16 * δ) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let σ : Euc 4 →L[ℝ] Euc 4 := s • ContinuousLinearMap.id ℝ (Euc 4)
  let a (z : Euc 4) := C.chartScalar (σ z)
  have hz' z (hz : ‖z‖ = 1) : ‖σ z‖ = s := by
    change ‖s • z‖ = s
    simp [norm_smul, hz, abs_of_pos (C.start_pos.trans hs)]
  have hg z (hz : ‖z‖ = 1) := (C.chartScalar_smoothAt (hs.trans_eq (hz' z hz).symm))
    |>.differentiableAt (by simp)
  have ha z (hz : ‖z‖ = 1) : DifferentiableAt ℝ a z :=
    (hg z hz).comp z σ.differentiableAt
  have hrot' (u v : Euc 4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z : Euc 4) (hz : ‖z‖ = 1) :
      ‖fderiv ℝ a z (planeGenerator u v z)‖ ≤ 16 * δ := by
    let L : (Euc 4 →L[ℝ] Euc 4) →ₗ[ℝ] ℝ :=
      (fderiv ℝ C.chartScalar (σ z)).toLinearMap.comp
        (ContinuousLinearMap.apply ℝ (Euc 4) (σ z)).toLinearMap
    have hb (i j : Fin 4) (hij : i < j) : ‖L (planeGenerator (e i) (e j))‖ ≤ δ :=
      hrot i j hij (σ z) (hz' z hz)
    have hplane := norm_rotation_action_le_of_basis e L hδ hb u v hu hv
    norm_num at hplane
    have hd : fderiv ℝ a z = (fderiv ℝ C.chartScalar (σ z)).comp σ :=
      ((hg z hz).hasFDerivAt.comp z σ.hasFDerivAt).fderiv
    rw [hd]
    change ‖fderiv ℝ C.chartScalar (s • z) (s • planeGenerator u v z)‖ ≤ _
    rw [← map_smul]
    exact hplane
  apply sphere_oscillation_of_generator_bound (by simp) a ha
    (fun u v hu hv _ z hz => hrot' u v hu hv z hz) θ north hθ norm_north

/-- All Cartesian jets of the angular scalar error decay, with error measured against
the actual scalar along the fixed normal ray. -/
theorem shellJetDecay_rayScalar_of_generator_bounds (C : NormalEndChart g f)
    {D b S : ℝ} (hD : 0 < D) (hb : 0 < b)
    (hrot : ∀ i j : Fin 4, i < j → ∀ x : Euc 4, S < ‖x‖ →
      ‖fderiv ℝ C.chartScalar x (planeGenerator
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) x)‖ ≤
        D * Real.exp (-b * ‖x‖))
    (hj : PolynomialJetGrowth (fun x => C.chartScalar x - C.rayScalar ‖x‖)) :
    ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖) := by
  apply shellJetDecay_of_interpolation (S := C.start) _ C.scalar_angular_difference_smooth hj
  refine ⟨Real.pi * (16 * D), by positivity, b, hb, max C.start S, ?_⟩
  intro x hx
  have hs := (le_max_left _ _).trans_lt hx
  have hx' : ‖x‖ ≠ 0 := (C.start_pos.trans hs).ne'
  let θ := ‖x‖⁻¹ • x
  have hu : ‖θ‖ = 1 := by simp [θ, norm_smul, hx']
  have hback : ‖x‖ • θ = x := by simp [θ, smul_smul, hx']
  have h := C.scalar_oscillation_on_level hs
    (show 0 ≤ D * Real.exp (-b * ‖x‖) by positivity)
    (fun i j hij y hy => by
      simpa only [hy] using hrot i j hij y (hy.symm ▸ (le_max_right _ _).trans_lt hx)) θ hu
  rw [hback] at h
  exact h.trans_eq (by ring)

end BryantBlueprint.NormalEndChart
