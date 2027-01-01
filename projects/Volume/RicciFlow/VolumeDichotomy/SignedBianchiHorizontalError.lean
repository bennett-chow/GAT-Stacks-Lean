/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiHorizontal
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceConclusion

/-! # Estimating the actual radial and divergence errors in the horizontal row -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory ProbabilityTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The two actual geometric errors in the horizontal Bianchi row. Only a
zeroth-order bound on b is used; no derivative of b or of C0 is bounded here. -/
theorem bianchi_horizontal_error_bound
    (g : SmoothRiemannianMetric I M) (ν : SmoothTangentField (I := I) (M := M))
    (x : M) (V : TangentSpace I x) (b B A D e : ℝ) (hB : 0 ≤ B)
    (hV : g.inner x V V = 1) (hb : |b| ≤ B)
    (hdiv : |covDiv0SField g (signedPlaneTensor g ν) x ![V]| ≤ A * e)
    (hnorm : Real.sqrt (g.inner x (projectedEvolutionFieldDerivative g ν ν x)
      (projectedEvolutionFieldDerivative g ν ν x)) ≤ D * e) :
    |covDiv0SField g (signedPlaneTensor g ν) x ![V] +
      (b / 2) * g.inner x (projectedEvolutionFieldDerivative g ν ν x) V| ≤
      (A + B * D / 2) * e := by
  let q := projectedEvolutionFieldDerivative g ν ν x
  have hcs := g.metric_inner_cauchy_schwarz_sq x q V
  rw [hV, mul_one] at hcs
  have hqq : 0 ≤ g.inner x q q := metric_inner_self_nonneg g x q
  have hinner : |g.inner x q V| ≤ Real.sqrt (g.inner x q q) := by
    have hs := Real.sq_sqrt hqq
    have hn := Real.sqrt_nonneg (g.inner x q q)
    have ha := abs_nonneg (g.inner x q V)
    have hab := sq_abs (g.inner x q V)
    nlinarith only [hcs, hs, hn, ha, hab]
  have hbhalf : |b / 2| ≤ B / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hb (by norm_num)
  calc
    _ ≤ |covDiv0SField g (signedPlaneTensor g ν) x ![V]| +
        |b / 2| * |g.inner x q V| := by
      simpa only [abs_mul] using (abs_add_le
        (covDiv0SField g (signedPlaneTensor g ν) x ![V]) ((b / 2) * g.inner x q V))
    _ ≤ A * e + (B / 2) * (D * e) := add_le_add hdiv
      (mul_le_mul hbhalf (hinner.trans hnorm) (abs_nonneg _) (by positivity))
    _ = _ := by ring

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full ambient horizontal error is uniformly O(e_f) on the original
scalar exterior, for every lower-trace coefficient bounded by the fixed B.
Both error bounds come from the genuine zero-AVR divergence/radial theorems. -/
theorem original_horizontal_bianchi_error_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (B : ℝ) (hB : 0 ≤ B) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ ν : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f →
      ∀ V : TangentSpace 𝓘(ℝ, E) x, g.inner x V V = 1 → ∀ b : ℝ, |b| ≤ B →
      |covDiv0SField g (signedPlaneTensor g ν) x ![V] +
        (b / 2) * g.inner x (projectedEvolutionFieldDerivative g ν ν x) V| ≤
        C * signedBandError (f x) := by
  obtain ⟨F₁,A,hF₁,hA,ha⟩ :=
    original_signed_plane_divergence_bound_on_scalar_band_of_zero_avr
      hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₂,D,_,hD,hd⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₁ F₂,A + B * D / 2,hF₁.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx hS ν hν V hV b hb
  have hx₁ := (le_max_left F₁ F₂).trans hx
  have hx₂ := (le_max_right F₁ F₂).trans hx
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith [hF₁.trans hx₁]
  have hcov := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ν.mdifferentiableAt
    ((potentialUnitNormal_contMDiffAt g f.contMDiff x hp).mdifferentiableAt (by simp))
    (by simp) hν
  have hνx : ν x = potentialUnitNormal g f x := hν.self_of_nhds
  have hnormal : g.inner x (potentialUnitNormal g f x) (potentialUnitNormal g f x) = 1 :=
    potentialUnitNormal_unit g f x hp
  have hq : projectedEvolutionFieldDerivative g ν ν x =
      (LeviCivita g).toFun (potentialUnitNormal g f) x (potentialUnitNormal g f x) := by
    change metricCov g (fun y => ν y) x (ν x) = _
    rw [hcov, hνx]
    rfl
  have hnorm : Real.sqrt (g.inner x (projectedEvolutionFieldDerivative g ν ν x)
      (projectedEvolutionFieldDerivative g ν ν x)) ≤ D * signedBandError (f x) := by
    rw [hq]
    exact hd x hx₂ hS (potentialUnitNormal g f x) hnormal
  exact bianchi_horizontal_error_bound g ν x V b B A D (signedBandError (f x)) hB
    hV hb (ha x hx₁ hS ν hν V hV) hnorm

end RicciFlow.VolumeDichotomy
