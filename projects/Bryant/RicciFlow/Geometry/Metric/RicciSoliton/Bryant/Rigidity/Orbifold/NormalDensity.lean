/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ChartGram
import DifferentialGeometry.Geometry.Comparison.Volume.JacobianBounds
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Coercivity of the normal-chart Gram tensor controls its volume density
The determinant is estimated in an orthonormal basis. The fixed Haar normalization
converts it to the density used by the pinned change-of-variables theorem. -/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The determinant lower bound for a positive four-dimensional metric uses the
power two because the volume density is the square root of the determinant. -/
theorem volume_density_lower (x : V) {J : ℝ} (hJ : 0 < J)
    (hco : ∀ v : V, ‖v‖ ^ 2 ≤ J * C.gram x v v) :
    J⁻¹ ^ 2 ≤ (Measure.addHaarScalarFactor (modelHaar (E := V)) volume : ℝ) *
      paramDensity g C.chart x := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let Q := (C.gram x).toBilinForm
  let G := LinearMap.BilinForm.toMatrix b.toBasis Q
  have hG : G.PosSemidef :=
    (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b.toBasis).mp
      (pullbackMetricCoefficients_isPosSemidef g C.chart x)
  have hcart (v : V) :
      Q v v = dotProduct (star (v : Fin 4 → ℝ)) (G.mulVec (v : Fin 4 → ℝ)) := by
    have h := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b.toBasis Q v v
    have hv : ⇑(b.toBasis.repr v) = (v : Fin 4 → ℝ) := funext fun i =>
      PiLp.basisFun_repr 2 ℝ (Fin 4) v i
    simpa only [hv, star_trivial] using h
  have hray (v : V) (hv : ‖v‖ = 1) :
      J⁻¹ ≤ RCLike.re (dotProduct (star (v : Fin 4 → ℝ)) (G.mulVec (v : Fin 4 → ℝ))) := by
    rw [RCLike.re_to_real]
    rw [← hcart, inv_eq_one_div, div_le_iff₀ hJ, mul_comm]
    change 1 ≤ J * C.gram x v v
    simpa only [hv, one_pow] using hco v
  have hdet := sqrt_pow_le_sqrt_det_of_rayleigh hG (inv_nonneg.mpr hJ.le) hray
  have hchange := modelHaarScalarFactor_mul_sqrt_det_toMatrix Q b
  have hmat : LinearMap.BilinForm.toMatrix (chartModelBasis V) Q = paramGramMatrix g C.chart x := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, paramGramMatrix_apply]
    rfl
  rw [hmat] at hchange
  change _ ≤ _ * Real.sqrt (paramGramMatrix g C.chart x).det
  rw [hchange]
  simpa only [Fintype.card_fin, show J⁻¹ ^ 4 = (J⁻¹ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)] using hdet

end BryantBlueprint.NormalEndChart
