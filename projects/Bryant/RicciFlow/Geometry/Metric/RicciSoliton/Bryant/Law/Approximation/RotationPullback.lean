/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarRotationStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingRicciJets

/-! # Identification of the rescaled Lie strain with its intrinsic pullback representative -/

noncomputable section
open Filter Manifold Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Intrinsic pullback of the actual Lie derivative on the exterior where the field is
the chosen rotation. The normalization agrees with that of the metric. -/
theorem normalMovingTensor_rotation_lift (A : E₄ →L[ℝ] E₄) (ha : ∀ z, ⟪z, A z⟫_ℝ = 0)
    (U : Vec) (hU : ∀ y : E₄, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    (H : Two) (hH : ∀ p a b, H p (vec2 (I := I₄) a b) = lieDerivMetric g U p a b)
    {R t : ℝ} (hr : 0 < R) {y : E₄} (hy : y ≠ 0)
    (hs : C.start + 2 < movingHeight R t (Real.log ‖y‖)) (v w : E₄) :
    normalMovingTensor C R R⁻¹ t H y v w = rotationStrainForm (polarGramModel C R t) y A v w := by
  let F := logPolarMap R t
  have h₀ : C.start < movingHeight R t (Real.log ‖y‖) := by linarith only [hs]
  have hx : F y ∈ C.chart.source := (mem_normalMovingChart C hr hy h₀).2
  have hn : ‖F y‖ = movingHeight R t (Real.log ‖y‖) := by
    have hu : ‖BryantBlueprint.radialDirection y‖ = 1 := norm_radialDirection (norm_pos_iff.mpr hy)
    rw [show F y = _ from logPolarMap_eq ..,norm_smul,Real.norm_of_nonneg
      (C.start_pos.trans h₀).le,hu,mul_one]
  have hcs := C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hd := (hcs.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((logPolarMap_contDiffAt R t hy).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt_model
  rw [C.polarGramModel_rotation hr A ha hy h₀,normalMovingTensor,hH]
  change R⁻¹ * lieDerivMetric g U (C.chart (F y)) (mfderiv I₄ I₄ (C.chart ∘ F) y v)
    (mfderiv I₄ I₄ (C.chart ∘ F) y w) = _
  rw [hd.mfderiv]
  exact congrArg (R⁻¹ * ·) (C.lieDerivMetric_rotation_lift A U hU (hn ▸ hs) _ _)

/-- Equality of neighboring coefficients allows their full first derivatives to be compared. -/
theorem rotation_lift_pullbackGerm (A : E₄ →L[ℝ] E₄) (ha : ∀ z, ⟪z, A z⟫_ℝ = 0) (U : Vec)
    (hU : ∀ y : E₄, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    (H : Two) (hH : ∀ p a b, H p (vec2 (I := I₄) a b) = lieDerivMetric g U p a b)
    {R t : ℝ} (hr : 0 < R) {K : Set E₄}
    (P : PullbackGerm (normalMovingChart C R t hr) (scaleMetric R⁻¹ (inv_pos.mpr hr) g)
      (R⁻¹ • H) K) {y : E₄} (hy : y ∈ P.region) (hy₀ : y ≠ 0)
    (hs : C.start + 2 < movingHeight R t (Real.log ‖y‖)) :
    ∀ᶠ z in 𝓝 y, ∀ v w : E₄, P.tensor z (vec2 (I := I₄) v w) =
      rotationStrainForm (polarGramModel C R t) z A v w := by
  have hcont : ContinuousAt (fun u : E₄ => movingHeight R t (Real.log ‖u‖)) y :=
    continuousAt_const.add (continuousAt_const.mul
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr hy₀)).comp continuous_norm.continuousAt))
  filter_upwards [P.region.isOpen.mem_nhds hy,isOpen_ne.mem_nhds hy₀,
    hcont.tendsto.eventually (lt_mem_nhds hs)] with z hz hz₀ hL
  intro v w
  exact (P.normal_tensor C hr hz v w).symm.trans
    (C.normalMovingTensor_rotation_lift A ha U hU H hH hr hz₀ hL v w)

end BryantBlueprint.NormalEndChart
