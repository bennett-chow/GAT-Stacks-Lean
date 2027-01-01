/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureEnergy.Measure
import DifferentialGeometry.Topology.Homology.EulerCharacteristic

/-! # The local four-dimensional Chern–Gauss–Bonnet energy estimate (8.82) -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Riemannian Integral.Measure Tensor0SBundle
universe u

/-- A fixed finite list of homeomorphism types uniformly bounds the genuine Euler
characteristic computed by singular homology over the given field. -/
theorem abs_eulerChar_le_of_finite_models (k : Type u) [Field k] {N : ℕ}
    (models : Fin N → TopCat.{u}) (X : TopCat.{u})
    (hx : ∃ i, Nonempty (X ≃ₜ models i)) :
    |(Homology.eulerChar k X : ℝ)| ≤ ∑ j, |(Homology.eulerChar k (models j) : ℝ)| := by
  obtain ⟨i,⟨h⟩⟩ := hx
  rw [Homology.eulerChar_eq_of_homeomorph k h]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (Homology.eulerChar k (models j) : ℝ))
    (Finset.mem_univ i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local energy from the full four-dimensional Chern–Gauss–Bonnet identity, the actual
Ricci norm, topological Euler characteristic, volume and signed boundary integral. -/
theorem curvatureEnergy_le_of_chernGaussBonnet (k : Type u) [Field k]
    (g : SmoothRiemannianMetric I M) (U : Set M) (hU : IsCompact U)
    {N B : ℝ}
    (hRic : ∀ x ∈ U, Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ N)
    (hGB : (Homology.eulerChar k (TopCat.of U) : ℝ) =
      (∫ x in U, riemannCurvatureNorm g x ^ 2 - 4 * normSq0S g x 2 (metricRicciAt g x) +
        metricScalarAt g x ^ 2 ∂riemannianVolumeMeasure I M g) / (32 * Real.pi ^ 2) + B) :
    curvatureEnergy g U ≤ ENNReal.ofReal
      (32*Real.pi^2*(|(Homology.eulerChar k (TopCat.of U) : ℝ)|+|B|) +
        4*N^2*(riemannianVolumeMeasure I M g).real U) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K (x : M) := riemannCurvatureNorm g x^2
  let Q (x : M) := normSq0S g x 2 (metricRicciAt g x)
  let S (x : M) := metricScalarAt g x^2
  have hK : IntegrableOn K U μ :=
    ((continuous_riemannCurvatureNorm g).pow 2).continuousOn.integrableOn_compact hU
  have hQ : IntegrableOn Q U μ := by
    have hc := normSq0S_cont g (metricRicci g)
    simpa only [metricRicci_apply,Q] using hc.continuousOn.integrableOn_compact (μ := μ) hU
  have hS : IntegrableOn S U μ :=
    ((metricScalar_smooth g).continuous.pow 2).continuousOn.integrableOn_compact hU
  have hr : (∫ x in U, Q x ∂μ) ≤ N^2 * μ.real U := by
    have h := setIntegral_mono_on hQ
      (continuous_const.continuousOn.integrableOn_compact (μ := μ) hU) hU.measurableSet
      (g := fun _ => N^2) (fun x hx => by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hRic x hx) 2
        rw [Real.sq_sqrt (normSq0S_nonneg ..)] at h
        exact h)
    simpa only [setIntegral_const,smul_eq_mul,mul_comm (μ.real U)] using h
  have hspos : 0 ≤ ∫ x in U, S x ∂μ := integral_nonneg fun x => sq_nonneg _
  change _ = (∫ x in U, K x - 4*Q x + S x ∂μ)/(32*Real.pi^2) + B at hGB
  have hib : IntegrableOn (fun x => K x - 4*Q x) U μ := hK.sub (hQ.const_mul 4)
  rw [integral_add hib hS,integral_sub hK (hQ.const_mul 4),
    integral_const_mul] at hGB
  have hid := (eq_div_iff (by positivity : 32*Real.pi^2 ≠ 0)).mp (sub_eq_iff_eq_add.mpr hGB)
  have hchi := le_abs_self (Homology.eulerChar k (TopCat.of U) : ℝ)
  have hB := neg_le_abs B
  rw [curvatureEnergy_apply _ hU.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hK (.of_forall fun x => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hchi hB)
    (by positivity : 0 ≤ 32*Real.pi^2)]

end DifferentialGeometry.FourManifold
