/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.GeometricHamilton
import RicciFlow.Geometry.Flow.RicciFlow.ReversedHamiltonGeometry

/-! # Complete conjugate Ricci-flow Hamilton estimate from actual curvature bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A dimension and curvature dependent constant uniform in amplitude and every
shortened slab whose length is at most the given upper length. -/
def conjugateHamiltonConstant (n : ℕ) (B₀ B₁ T : ℝ) : ℝ :=
  hamiltonPotentialConstant (2 * (((n : ℝ) - 1) * B₀))
    ((n : ℝ)^6 * B₁^2) ((n : ℝ)^2 * B₀) T

/-- Positivity of the explicit coefficient, including the zero-curvature case. -/
theorem conjugateHamiltonConstant_pos (n : ℕ) {B₀ B₁ T : ℝ}
    (hB₀ : 0 ≤ B₀) (hT : 0 ≤ T) : 0 < conjugateHamiltonConstant n B₀ B₁ T := by
  unfold conjugateHamiltonConstant hamiltonPotentialConstant
  positivity

/-- The reversed conjugate estimate is proved for the actual family g(b-s),
including the scalar potential and its gradient derived from curvature. No
kernel, mass, pole, lower solution bound or preliminary gradient is assumed. -/
theorem conjugate_ricci_flow_hamilton
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B₀ B₁ A : ℝ}
    (hab : a < b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (hDRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 1 (g t) x ≤ B₁)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Icc 0 (b - a), ∀ x, 0 ≤ u s x)
    (hA : ∀ s ∈ Icc 0 (b - a), ∀ x, u s x ≤ A)
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s) :
    ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x →
      s * ((g (b - s)).inner x (gradientFun (g (b - s)) (u s) x)
        (gradientFun (g (b - s)) (u s) x) / u s x) ≤
        conjugateHamiltonConstant (Module.finrank ℝ E) B₀ B₁ T *
          (hamiltonEntropy A (u s x) + u s x) := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * B₀
  have hn1 : 1 ≤ Module.finrank ℝ E := by omega
  have hκ : 0 ≤ κ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn1)) hB₀
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hcc : MapsTo (fun s => b - s) (Icc 0 (b - a)) (Icc a b) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hoo : MapsTo (fun s => b - s) (Ioo 0 (b - a)) (Ioo a b) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨hRic₀, Λ, hΛ, hlower, hupper⟩ :=
    hamilton_reference_geometry g hab hn1 hB₀ hflow (hc b hbb) hRm
  have hRic (s : ℝ) (hs : s ∈ Ioo 0 (b - a)) (x : M) (v : TangentSpace I x) :
      |ricciTensor (g (b - s)) x v v| ≤ κ * (g (b - s)).inner x v v :=
    abs_ricci_le_of_curvature_bound (g (b - s)) hn1
      (hRm (b - s) ⟨(hoo hs).1.le, (hoo hs).2.le⟩) x v
  have hh := hamilton_estimate_from_local_geometry S hS (fun s => b - s)
    (continuous_const.sub continuous_id) (by simpa using hT) hn hκ
    (show 0 ≤ 2 * κ by positivity)
    (show 0 ≤ (Module.finrank ℝ E : ℝ)^2 * B₀ by positivity)
    (show 0 ≤ (Module.finrank ℝ E : ℝ)^6 * B₁^2 by positivity)
    hcc hoo (fun s _ => (hasDerivAt_id s).const_sub b |>.differentiableAt)
    (fun s _ => by
      have hd : HasDerivAt (fun r : ℝ => b - r) (-1) s := (hasDerivAt_id s).const_sub b
      rw [hd.deriv]
      norm_num)
    (fun s hs => hc (b - s) (hcc hs)) hRic
    (reversed_ricci_flow_locally_smooth g hflow)
    u (fun s => metricScalarAt (g (b - s)))
    (fun s x => -metricRicciAt (g (b - s)) x) hu
    (fun s _ => metricScalar_smooth (g (b - s))) hpos hA
    (fun s hs x v w => by
      simpa only [S] using reversed_ricci_flow_metric_derivative g hflow hs x v w)
    (fun s hs x v => by
      change -metricRicciAt (g (b - s)) x (vec2 v v) -
        metricRicciAt (g (b - s)) x (vec2 v v) ≤ 2 * κ * (g (b - s)).inner x v v
      rw [metricRicciAt_apply_eq_ricciTensor]
      linarith only [(abs_le.mp (hRic s hs x v)).1])
    hheat (fun s hs x => (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm
      (g (b - s)) x).trans (mul_le_mul_of_nonneg_left
        (hRm (b - s) ⟨(hoo hs).1.le, (hoo hs).2.le⟩ x) (sq_nonneg _)))
    (fun s hs x => RicciFlow.Geometry.Curvature.scalar_gradient_le_of_curvDerivNorm_le
      (g (b - s)) x (hDRm (b - s) ⟨(hoo hs).1.le, (hoo hs).2.le⟩ x))
    (g b) (hc b hbb) hΛ hκ
    (show 0 ≤ (Module.finrank ℝ E : ℝ)^2 * B₀ by positivity) hRic₀
    (fun s hs => hlower (b - s) (hcc hs)) (fun s hs => hupper (b - s) (hcc hs))
    (fun s hs x => reversed_volume_rate_le_of_curvature_bound g hflow hRm hs x)
  simpa only [sub_zero, conjugateHamiltonConstant, κ, S] using hh

end RicciFlow.Analysis.Parabolic
