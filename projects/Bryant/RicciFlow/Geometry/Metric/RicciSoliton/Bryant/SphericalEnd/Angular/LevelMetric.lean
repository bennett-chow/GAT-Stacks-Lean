/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.AngularJets
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.PolarCoordinates

/-! # The intrinsic metric on the marked spherical link

Law's metric in (2.10) is the pullback of the normalized soliton metric to
the fixed sphere by `θ ↦ C.chart (s • θ)`, divided by `4s`. We construct that
metric by pullback under the level immersion and compare its intrinsic covariant
seminorm at order zero with the angular operator norm.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The transported parametrization of the level of height `s` on the fixed link. -/
def levelSphereMap (s : ℝ) (q : S) := C.chart (s • (q : V))

private theorem sphereScale_smooth (s : ℝ) :
    ContMDiff (𝓡 3) I₄ ∞ (fun q : S => s • (q : V)) :=
  (show ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun _ : S => s) from contMDiff_const).smul
     (contMDiff_coe_sphere (m := ∞) (E := V) (n := 3))

theorem levelSphereMap_smooth {s : ℝ} (hs : C.start < s) :
    ContMDiff (𝓡 3) I₄ ∞ (C.levelSphereMap s) := fun q =>
  (C.chart.contMDiffOn_toFun.contMDiffAt
    (C.chart.open_source.mem_nhds (C.ray_mem hs (norm_eq_of_mem_sphere q)))).comp q
    ((sphereScale_smooth s).contMDiffAt)

/-- Differential of the level parametrization in the original normal coordinates. -/
theorem dlevelSphereMap {s : ℝ} (hs : C.start < s) (q : S) (v : TangentSpace (𝓡 3) q) :
    mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q v =
      mfderiv I₄ I₄ C.chart (s • (q : V)) (s • dIncl (n := 3) q v) := by
  have hc := (contMDiff_coe_sphere (m := ∞) (E := V) (n := 3)).contMDiffAt
    (x := q) |>.mdifferentiableAt (by simp)
  change mfderiv (𝓡 3) I₄ (C.chart ∘ fun z : S => s • (z : V)) q v = _
  rw [mfderiv_comp q (C.chart.mdifferentiableAt (by simp) (C.ray_mem hs (norm_eq_of_mem_sphere q)))
    ((sphereScale_smooth s).contMDiffAt.mdifferentiableAt (by simp))]
  change mfderiv I₄ I₄ C.chart (s • (q : V))
    (mfderiv (𝓡 3) I₄ (s • ((↑) : S → V)) q v) = _
  rw [const_smul_mfderiv hc]
  rfl

private theorem levelSphereMap_injective_mfderiv {s : ℝ} (hs : C.start < s) (q : S) :
    Function.Injective (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q) := by
  have hc := C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ (C.ray_mem hs (norm_eq_of_mem_sphere q))
  have hinj : Function.Injective (mfderiv I₄ I₄ C.chart (s • (q : V))) :=
    (hc.mfderivToContinuousLinearEquiv (by simp)).injective
  intro v w h
  rw [C.dlevelSphereMap hs, C.dlevelSphereMap hs] at h
  have hd := (smul_right_injective V (C.start_pos.trans hs).ne') (hinj h)
  exact injective_mvfderiv_subtypeVal_sphere q hd

/-- The pullback `F_s^*g / (4s)` on the fixed sphere. Below the initial height
we use the round metric to present a family indexed by all real heights. -/
def normalizedLevelMetric (s : ℝ) : SmoothRiemannianMetric (𝓡 3) S :=
  if hs : C.start < s then
    scaleMetric (4 * s)⁻¹ (inv_pos.mpr (mul_pos (by norm_num) (C.start_pos.trans hs)))
      (g.pullbackOfImmersion (C.levelSphereMap s) (C.levelSphereMap_smooth hs)
        (C.levelSphereMap_injective_mfderiv hs))
  else roundMetric (n := 3)

/-- The intrinsic form is the pullback of the ambient metric by the level map. -/
theorem normalizedLevelMetric_pullback_inner {s : ℝ} (hs : C.start < s) (q : S)
    (v w : TangentSpace (𝓡 3) q) :
    (C.normalizedLevelMetric s).inner q v w = (4 * s)⁻¹ * g.inner (C.levelSphereMap s q)
      (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q v) (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q w) := by
  rw [normalizedLevelMetric, dite_eq_left hs, scaleMetric_inner,
    SmoothRiemannianMetric.pullbackOfImmersion_inner]

theorem normalizedLevelMetric_inner {s : ℝ} (hs : C.start < s) (q : S)
    (v w : TangentSpace (𝓡 3) q) :
    (C.normalizedLevelMetric s).inner q v w =
      (s / 4) * C.gram (s • (q : V)) (dIncl (n := 3) q v) (dIncl (n := 3) q w) := by
  rw [C.normalizedLevelMetric_pullback_inner hs, C.dlevelSphereMap hs, C.dlevelSphereMap hs]
  change (4 * s)⁻¹ * C.gram (s • (q : V)) (s • dIncl (n := 3) q v)
    (s • dIncl (n := 3) q w) = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(C.start_pos.trans hs).ne']

/-- Intrinsic smooth metric convergence on the fixed marked sphere, measured
by the round metric's connection and Hilbert--Schmidt norms at all orders. -/
def IntrinsicRoundLimit : Prop :=
  ∀ k : ℕ, ∀ ε > 0, ∀ᶠ s in atTop,
    metricDerivNormSupOn (I := 𝓡 3) univ k (C.normalizedLevelMetric s)
      (roundMetric (n := 3)) (roundMetric (n := 3)) < ε

/-- The zeroth covariant seminorm dominates the angular operator norm after
the sphere inclusion identifies tangent vectors with the orthogonal hyperplane. -/
theorem IntrinsicRoundLimit.uniformRound (h : C.IntrinsicRoundLimit) : C.UniformRoundLimit := by
  intro ε hε
  filter_upwards [h 0 ε hε, eventually_gt_atTop C.start] with s hnorm hs
  intro θ hθ v w
  let q : S := ⟨θ, by simpa using hθ⟩
  have hproj (z : V) : ∃ Z : TangentSpace (𝓡 3) q, dIncl (n := 3) q Z = angularPart θ z := by
    change angularPart θ z ∈ (mvfderiv (𝓡 3) ((↑) : S → V) q).range
    rw [range_mvfderiv_subtypeVal]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_angularPart θ z hθ)
  obtain ⟨v', hv⟩ := hproj v
  obtain ⟨w', hw⟩ := hproj w
  let G := roundMetric (E := V) (n := 3)
  let H := C.normalizedLevelMetric s
  have hb := metricDifference_abs_le H G G q v' w'
  have hh := metricDerivNorm_le_metricDerivNormSupOn H G q
  have he : (C.normalizedLevelMetric s).inner q v' w' = C.angularForm s θ v w / (4 * s) := by
    rw [C.normalizedLevelMetric_inner hs, hv, hw]
    change s / 4 * C.gram (s • θ) _ _ = s ^ 2 * C.gram (s • θ) _ _ / (4 * s)
    field_simp [(C.start_pos.trans hs).ne']
  simp only [H, G, he, roundMetric_inner, hv, hw, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)] at hb
  exact hb.trans (by gcongr; exact (hh.trans hnorm.le))

end BryantBlueprint.NormalEndChart
