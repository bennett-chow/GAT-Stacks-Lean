/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CartesianMixed

/-! # Radial extension of a metric on the link to the punctured Euclidean space -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology InnerProductSpace

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The angular part of the Euclidean polar-coordinate diffeomorphism. -/
def sphereDirection (y : V) : S := ((euclideanPolarDiffeomorph (E := V) (n := 3)).symm y).1

theorem sphereDirection_val {y : V} (hy : y ≠ 0) : (sphereDirection y : V) = radialDirection y :=
  euclideanPolarDiffeomorph_symm_fst_val (n := 3) hy

theorem sphereDirection_smooth : ContMDiffOn I₄ (𝓡 3) ∞ sphereDirection {0}ᶜ :=
  contMDiff_fst.comp_contMDiffOn (euclideanPolarDiffeomorph (E := V) (n := 3)).contMDiffOn_invFun

theorem dIncl_sphereDirection {y : V} (hy : y ≠ 0) (v : V) :
    dIncl (n := 3) (sphereDirection y) (mfderiv I₄ (𝓡 3) sphereDirection y v) =
      ‖y‖⁻¹ • angularPart (radialDirection y) v := by
  have hν := (sphereDirection_smooth.contMDiffAt (isOpen_compl_singleton.mem_nhds hy))
    |>.mdifferentiableAt (by simp)
  have hin := (contMDiff_coe_sphere (m := ∞) (n := 3) (E := V)).contMDiffAt
    (x := sphereDirection y) |>.mdifferentiableAt (by simp)
  have hd := congrArg (fun L => L v) (mfderiv_comp y hin hν).symm
  have he : ((↑) ∘ sphereDirection : V → V) =ᶠ[𝓝 y] radialDirection := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact sphereDirection_val hz
  change dIncl (n := 3) _ _ = _
  calc
    _ = mfderiv I₄ I₄ (((↑) : S → V) ∘ sphereDirection) y v := hd
    _ = _ := by
      rw [mfderiv_eq_fderiv]
      have hF : fderiv ℝ (((↑) : S → V) ∘ sphereDirection) y = fderiv ℝ radialDirection y :=
        he.fderiv_eq
      rw [hF]
      exact fderiv_radialDirection_apply (norm_pos_iff.mpr hy) v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Pullback by radial projection loses one factor of radius in each slot. The
factor `‖y‖²` restores the projected constant vectors tested by the angular jets. -/
theorem polarGram_eq_sphereDirection_pullback {s : ℝ} (hs : C.start < s) {y : V}
    (hy : y ≠ 0) (v w : V) :
    (s / 4) * C.polarGram v w (s, y) =
      ‖y‖ ^ 2 * pullbackMetricCoefficients (C.normalizedLevelMetric s) sphereDirection y v w := by
  rw [pullbackMetricCoefficients_apply, C.normalizedLevelMetric_inner hs,
    dIncl_sphereDirection hy, dIncl_sphereDirection hy, sphereDirection_val hy]
  change s / 4 * C.gram _ _ _ = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(norm_ne_zero_iff.mpr hy)]
  rfl

end BryantBlueprint.NormalEndChart
