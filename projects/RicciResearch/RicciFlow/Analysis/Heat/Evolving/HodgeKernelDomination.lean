/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeKernel
import RicciFlow.Analysis.Heat.Evolving.HodgePropagatorEstimates
import RicciFlow.Analysis.Integration.SmoothTestOrder
import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.CotangentNorm

/-! Pointwise domination of the actual covector kernel follows from
semigroup norm domination and smooth localization. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)
include hK

/-- Every actual directional kernel row satisfies the scalar-kernel bound
at every target point, obtained by localization against nonnegative smooth
tests. No pointwise kernel estimate is assumed. -/
theorem oneFormHeatSmoothRow_norm_le_kernel (x : M) (v : TangentSpace I x) (y : M) :
    Real.sqrt (normSq0S (g s) y 1 (oneFormHeatSmoothRow g hst hg hflow x v y)) ≤
      K x t y s * Real.sqrt ((g t).inner x v v) := by
  let σ := oneFormHeatSmoothRow g hst hg hflow x v
  let N : M → ℝ := fun z => normSq0S (g s) z 1 (σ z)
  let C := Real.sqrt ((g t).inner x v v)
  let μ := riemannianVolumeMeasure I M (g s)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hN : Continuous N := (normSq0S_smooth (g s) σ).continuous
  have hKc : Continuous (fun z => K x t z s) :=
    ((hK.smooth.contMDiff_spatial le_rfl hst le_rfl).comp
      (contMDiff_const.prodMk contMDiff_id (I := I))).continuous
  have hpoint : ∀ z, N z ≤ C * K x t z s * Real.sqrt (N z) := by
    apply continuous_le_of_integral_smooth_mul_le (I := I) μ hN
      ((continuous_const.mul hKc).mul hN.sqrt)
    intro φ hφ
    let η : Tensor0SField (I := I) (M := M) ∞ 1 :=
      ⟨fun z => φ z • σ z, φ.contMDiff.smul_section σ.contMDiff⟩
    have hp : (∫ z, φ z * N z ∂μ) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
      rw [← oneFormHeatSmoothRow_pairing]
      apply integral_congr_ae
      filter_upwards [] with z
      change φ z * normSq0S (g s) z 1 (σ z) = inner0S (g s) z 1 (σ z) (φ z • σ z)
      rw [inner0S_smul_right, normSq0S_eq_inner]
    have hdom := oneFormHeatMap_norm_le_kernelEvolution g hst hg hflow hK η x
    have he (z : M) : Real.sqrt (normSq0S (g s) z 1 (η z)) =
        φ z * Real.sqrt (N z) := by
      change Real.sqrt (normSq0S (g s) z 1 (φ z • σ z)) = _
      rw [normSq0S_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (hφ z)]
    have hv := abs_apply_le_norm0S (g t) x 1 (oneFormHeatMap g hst hg hflow η x)
      (fun _ => v)
    simp only [Fin.prod_univ_one] at hv
    have hb := (le_abs_self _).trans
      (hv.trans (mul_le_mul_of_nonneg_right hdom (Real.sqrt_nonneg _)))
    rw [← hp] at hb
    simp only [kernelEvolution, hst.ne', ↓reduceIte, he] at hb
    refine hb.trans_eq ?_
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with z
    change K x t z s * (φ z * Real.sqrt (N z)) * C =
      φ z * (C * K x t z s * Real.sqrt (N z))
    ring
  have hn : 0 ≤ N y := normSq0S_nonneg (g s) y 1 (σ y)
  have hc : 0 ≤ C * K x t y s :=
    mul_nonneg (Real.sqrt_nonneg _) (hK.positive s t le_rfl hst le_rfl x y).le
  have hroot : Real.sqrt (N y) ≤ C * K x t y s := by
    nlinarith [hpoint y, Real.sq_sqrt hn, Real.sqrt_nonneg (N y)]
  simpa only [mul_comm] using hroot

/-- The actual geometric kernel is bounded in operator norm by the scalar
kernel, expressed in the original initial and terminal covector norms. -/
theorem oneFormHeatKernel_norm_le (x y : M) (a : Tensor0SSpace 1 I y) :
    Real.sqrt (normSq0S (g t) x 1 (oneFormHeatKernel g hst hg hflow x y a)) ≤
      K x t y s * Real.sqrt (normSq0S (g s) y 1 a) := by
  have hKp := (hK.positive s t le_rfl hst le_rfl x y).le
  have hC := mul_nonneg hKp (Real.sqrt_nonneg (normSq0S (g s) y 1 a))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hC, (normSq0S_one_le_iff (g t) x _ hC).mpr ?_⟩
  intro v
  rw [oneFormHeatKernel_apply]
  have hi := abs_inner0S_le (g s) y 1 (oneFormHeatSmoothRow g hst hg hflow x v y) a
  exact hi.trans ((mul_le_mul_of_nonneg_right
    (oneFormHeatSmoothRow_norm_le_kernel g hst hg hflow hK x v y)
    (Real.sqrt_nonneg _)).trans_eq (by ring))

end RicciFlow.Analysis.Heat.Evolving
