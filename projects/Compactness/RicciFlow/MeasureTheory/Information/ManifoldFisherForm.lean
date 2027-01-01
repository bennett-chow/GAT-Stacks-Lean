/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.SmoothManifoldDensityScore
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-!
# The actual manifold score form and its metric endomorphism

The reference measure is fixed while the pole varies. Every integral uses the
actual density at that pole and the actual intrinsic logarithmic derivative.
The unscaled score form is symmetric and nonnegative without a mass-one law.
Its metric representative uses the existing metricFlatEquiv; no competing
metric, tangent space or ambient inner-product instance is introduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff
namespace MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- A jointly C1 positive density has a continuous intrinsic score in every frozen direction. -/
theorem continuous_manifoldDensityScore (ρ : M → N → ℝ)
    (hρ : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry ρ))
    (hpos : ∀ z y, 0 < ρ z y) (p : M) (v : TangentSpace I p) :
    Continuous (manifoldDensityScore I ρ p v) := by
  have hlog : ContMDiff (J.prod I) 𝓘(ℝ, ℝ) 1
      (Function.uncurry (fun y z => Real.log (ρ z y))) := by
    intro z
    exact (Real.contDiffAt_log.mpr (hpos z.2 z.1).ne').comp_contMDiffAt
      (f := fun q : N × M => ρ q.2 q.1) (x := z)
      ((hρ.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffAt)
  have h := hlog.tangentMap_const_apply p v (m := 0) (by norm_num)
  have hh := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ)) (n := 0)).comp h
  convert! (contDiff_snd.contMDiff.comp hh).continuous using 1

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
variable (μ : Measure N) [IsFiniteMeasure μ] (ρ : M → N → ℝ)
  (hρ : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry ρ))
  (hpos : ∀ z y, 0 < ρ z y) (p : M)

omit [IsManifold I ∞ M] [TopologicalSpace N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem score_add (u v : TangentSpace I p) (y : N) :
    manifoldDensityScore I ρ p (u+v) y =
      manifoldDensityScore I ρ p u y + manifoldDensityScore I ρ p v y := by
  exact map_add (mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (ρ z y)) p) u v

omit [IsManifold I ∞ M] [TopologicalSpace N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem score_smul (c : ℝ) (v : TangentSpace I p) (y : N) :
    manifoldDensityScore I ρ p (c • v) y = c * manifoldDensityScore I ρ p v y := by
  exact map_smul (mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (ρ z y)) p) c v

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
include hρ in
private theorem density_finite :
    IsFiniteMeasure (μ.withDensity (fun y => ENNReal.ofReal (ρ p y))) :=
  isFiniteMeasure_withDensity_ofReal
    ((hρ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2

include hρ hpos in
private theorem score_product_integrable (u v : TangentSpace I p) :
    Integrable (fun y => manifoldDensityScore I ρ p u y * manifoldDensityScore I ρ p v y)
      (μ.withDensity (fun y => ENNReal.ofReal (ρ p y))) := by
  let := density_finite μ ρ hρ p
  exact ((continuous_manifoldDensityScore ρ hρ hpos p u).mul
    (continuous_manifoldDensityScore ρ hρ hpos p v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The actual unscaled Fisher form, integrated against the density at the chosen pole. -/
def manifoldDensityFisherForm :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => ∫ y,
        manifoldDensityScore I ρ p u y * manifoldDensityScore I ρ p v y
          ∂μ.withDensity (fun y => ENNReal.ofReal (ρ p y))
      map_add' := by
        intro v w
        simp_rw [score_add, mul_add]
        exact integral_add (score_product_integrable μ ρ hρ hpos p u v)
          (score_product_integrable μ ρ hρ hpos p u w)
      map_smul' := by
        intro c v
        simp_rw [score_smul, ← mul_assoc, mul_comm _ c, mul_assoc]
        exact integral_const_mul _ _ }
  map_add' := by
    intro u v
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp_rw [score_add, add_mul]
    exact integral_add (score_product_integrable μ ρ hρ hpos p u w)
      (score_product_integrable μ ρ hρ hpos p v w)
  map_smul' := by
    intro c u
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [score_smul, mul_assoc]
    exact integral_const_mul _ _

/-- The form is exactly the integral of the two actual score directions. -/
theorem manifoldDensityFisherForm_apply (u v : TangentSpace I p) :
    manifoldDensityFisherForm μ ρ hρ hpos p u v =
      ∫ y, manifoldDensityScore I ρ p u y * manifoldDensityScore I ρ p v y
        ∂μ.withDensity (fun y => ENNReal.ofReal (ρ p y)) := rfl

/-- Symmetry of the actual score form. -/
theorem manifoldDensityFisherForm_symm (u v : TangentSpace I p) :
    manifoldDensityFisherForm μ ρ hρ hpos p u v =
      manifoldDensityFisherForm μ ρ hρ hpos p v u := by
  simp only [manifoldDensityFisherForm_apply, mul_comm]

/-- Nonnegativity uses the actual square integral and needs no normalization. -/
theorem manifoldDensityFisherForm_nonneg (v : TangentSpace I p) :
    0 ≤ manifoldDensityFisherForm μ ρ hρ hpos p v v :=
  integral_nonneg (fun y => mul_self_nonneg (manifoldDensityScore I ρ p v y))

variable [FiniteDimensional ℝ E]

/-- The metric representative of a scaled actual Fisher form. -/
def manifoldDensityFisherEndomorphism (g : SmoothRiemannianMetric I M) (c : ℝ) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  (metricFlatEquiv g p).symm.toLinearMap.comp (c • manifoldDensityFisherForm μ ρ hρ hpos p)

/-- Metric pairing recovers the scaled actual Fisher form. -/
theorem manifoldDensityFisherEndomorphism_pairing (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u v : TangentSpace I p) :
    g.inner p (manifoldDensityFisherEndomorphism μ ρ hρ hpos p g c v) u =
      c * manifoldDensityFisherForm μ ρ hρ hpos p v u := by
  change metricFlatEquiv g p ((metricFlatEquiv g p).symm
    ((c • manifoldDensityFisherForm μ ρ hρ hpos p) v)) u = _
  rw [(metricFlatEquiv g p).apply_symm_apply]
  rfl

/-- Self-adjointness is stated in the chosen metric, with no implicit ambient metric change. -/
theorem manifoldDensityFisherEndomorphism_selfAdjoint (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u v : TangentSpace I p) :
    g.inner p u (manifoldDensityFisherEndomorphism μ ρ hρ hpos p g c v) =
      g.inner p (manifoldDensityFisherEndomorphism μ ρ hρ hpos p g c u) v := by
  rw [g.symm, manifoldDensityFisherEndomorphism_pairing,
    manifoldDensityFisherEndomorphism_pairing, manifoldDensityFisherForm_symm]

/-- A nonnegative scalar gives a positive semidefinite metric endomorphism. -/
theorem manifoldDensityFisherEndomorphism_nonneg (g : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 ≤ c) (v : TangentSpace I p) :
    0 ≤ g.inner p v (manifoldDensityFisherEndomorphism μ ρ hρ hpos p g c v) := by
  rw [g.symm, manifoldDensityFisherEndomorphism_pairing]
  exact mul_nonneg hc (manifoldDensityFisherForm_nonneg μ ρ hρ hpos p v)

/-- A terminal Gram pairing uses the full endomorphism square before any compression. -/
theorem manifoldDensityFisherEndomorphism_square_pairing (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u v : TangentSpace I p) :
    let A := manifoldDensityFisherEndomorphism μ ρ hρ hpos p g c
    g.inner p (A u) (A v) = g.inner p u (A (A v)) :=
  (manifoldDensityFisherEndomorphism_selfAdjoint μ ρ hρ hpos p g c u _).symm

end MeasureTheory
