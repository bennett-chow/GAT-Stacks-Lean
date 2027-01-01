/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EuclideanProduct
import RicciFlow.Analysis.Parabolic.EuclideanHeatKernel
import RicciFlow.Analysis.Integration.Measure.CompactVolumeSmoothness
import RicciFlow.Geometry.Operator.Laplacian.Product
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-! # The actual Gaussian adjoint density on a Euclidean product -/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem euclidean_compact_product_heat_density_integrable_mass_one
    (h : SmoothRiemannianMetric J N) {τ : ℝ} (hτ : 0 < τ) :
    let vol := riemannianVolumeMeasure J N h
    let g := (euclideanMetric (E := V)).prod h
    let k := fun p : V × N => heatKernel τ p.1 / (vol univ).toReal
    Integrable k (riemannianVolumeMeasure (𝓘(ℝ, V).prod J) (V × N) g) ∧
      (∫ p, k p ∂riemannianVolumeMeasure (𝓘(ℝ, V).prod J) (V × N) g) = 1 := by
  intro vol g k
  let : IsFiniteMeasure vol := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hvol : (vol univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (NeZero.ne (vol univ)) (measure_ne_top _ _)).ne'
  have he : (∫ p, k p ∂riemannianVolumeMeasure (𝓘(ℝ, V).prod J) (V × N) g) = 1 := by
    rw [← integral_euclidean_product_volume h]
    change (∫ p : V × N, heatKernel τ p.1 / (vol univ).toReal
      ∂(volume : Measure V).prod vol) = 1
    simp only [div_eq_mul_inv]
    rw [integral_prod_mul (heatKernel τ) (fun _ : N => (vol univ).toReal⁻¹),
      integral_heatKernel hτ, one_mul, integral_const]
    simpa only [smul_eq_mul, Measure.real] using mul_inv_cancel₀ hvol
  exact ⟨integrable_of_integral_eq_one he, he⟩
end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N]

theorem euclidean_compact_product_density_adjoint_heat
    (h : ℝ → SmoothRiemannianMetric J N) {U : Set ℝ} (hU : IsOpen U)
    (hh : ContMDiffOn (𝓘(ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p : ℝ × N => (⟨p.2, (h p.1).inner p.2⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y => TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ))) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) (ht0 : t < 0)
    (hpde : ∀ y : N, ∀ X Y : TangentSpace J y,
      HasDerivAt (fun s => (h s).inner y X Y) (-2 * ricciTensor (h t) y X Y) t)
    (hR : ∀ x y : N, metricScalarAt (h t) x = metricScalarAt (h t) y) (p : V × N) :
    let g := fun s => (euclideanMetric (E := V)).prod (h s)
    let k := fun s (z : V × N) =>
      heatKernel (-s) z.1 / ((riemannianMeasureFamily h s) univ).toReal
    HasDerivAt (fun s => k s p)
      (-laplacian (LeviCivita (g t)) (g t) (k t) p -
        (1 / 2) * traceTimeDerivMetric (𝓘(ℝ, V).prod J) g t p * k t p) t := by
  intro g k
  let c := (((riemannianMeasureFamily h t) univ).toReal)⁻¹
  have hkspace : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (k t) := by
    exact ((heatKernel_contDiff_space (-t)).contMDiff.comp contMDiff_fst).div_const _
  have hscaled : (fun x : V => k t (x, p.2)) = c • heatKernel (-t) := by
    funext x
    simp only [k, c, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hlap : laplacian (LeviCivita (g t)) (g t) (k t) p =
      c * laplacian (LeviCivita (euclideanMetric (E := V))) euclideanMetric
        (heatKernel (-t)) p.1 := by
    rw [laplacian_product_slices euclideanMetric (h t) hkspace, hscaled]
    have hc : laplacian (LeviCivita (h t)) (h t) (fun _ => k t p) p.2 = 0 :=
      laplacian_const (LeviCivita (h t)) (h t) (k t p) p.2
    change _ + laplacian (LeviCivita (h t)) (h t) (fun _ => k t p) p.2 = _
    rw [hc, add_zero]
    have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (heatKernel (-t)) :=
      (heatKernel_contDiff_space (-t)).contMDiff.of_le (by simp)
    exact laplacian_const_smul _ _ c (hs.mdifferentiable (by simp))
      ((gradientFun_contMDiffAt_one euclideanMetric hs.contMDiffAt).mdifferentiableAt (by simp))
  have hgdot : ∀ z : V × N, ∀ X Y : TangentSpace (𝓘(ℝ, V).prod J) z,
      HasDerivAt (fun s => (g s).inner z X Y) (-2 * ricciTensor (g t) z X Y) t := by
    intro z X Y
    simp only [g, SmoothRiemannianMetric.prod_inner, ricciTensor_productMetric]
    have hz : ricciTensor (euclideanMetric (E := V)) z.1 X.1 Y.1 = 0 :=
      euclideanMetric_ricciTensor z.1 X.1 Y.1
    change HasDerivAt (fun s => euclideanMetric.inner z.1 X.1 Y.1 +
      (h s).inner z.2 X.2 Y.2)
      (-2 * (ricciTensor (euclideanMetric (E := V)) z.1 X.1 Y.1 +
        ricciTensor (h t) z.2 X.2 Y.2)) t
    rw [hz, zero_add]
    simpa only [Pi.add_apply, zero_add] using!
      (hasDerivAt_const t (euclideanMetric.inner z.1 X.1 Y.1)).add (hpde z.2 X.2 Y.2)
  have htrace : traceTimeDerivMetric (𝓘(ℝ, V).prod J) g t p =
      -2 * metricScalarAt (h t) p.2 := by
    rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hgdot p]
    simp only [g, metricScalarAt_productMetric, euclideanMetric_scalarCurvature, zero_add]
  have htime := (heatKernel_intrinsic_heat_equation (neg_pos.mpr ht0) p.1).comp t
    (hasDerivAt_id t).neg
  have hc := hasDerivAt_inverse_volume_of_ricciFlow_constant_scalar h hU hh ht hpde
    (fun y => hR y p.2)
  have hd := htime.mul hc
  change HasDerivAt (fun s => k s p) _ t
  convert hd using 1
  · funext s
    simp only [k, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
  · rw [hlap, htrace]
    dsimp only [c, k, Function.comp_apply]
    simp only [div_eq_mul_inv]
    ring

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N]

theorem euclidean_compact_product_density_contMDiffOn
    (h : ℝ → SmoothRiemannianMetric J N) {U : Set ℝ} (hU : IsOpen U)
    (hneg : U ⊆ Iio 0)
    (hh : ContMDiffOn (𝓘(ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p : ℝ × N => (⟨p.2, (h p.1).inner p.2⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y => TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ))) (U ×ˢ univ))
    (hpde : ∀ t ∈ U, ∀ y : N, ∀ X Y : TangentSpace J y,
      HasDerivAt (fun s => (h s).inner y X Y) (-2 * ricciTensor (h t) y X Y) t)
    (hR : ∀ t ∈ U, ∀ x y : N, metricScalarAt (h t) x = metricScalarAt (h t) y) :
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞
      (fun p : ℝ × (V × N) =>
        heatKernel (-p.1) p.2.1 / ((riemannianMeasureFamily h p.1) univ).toReal)
      (U ×ˢ univ) := by
  have hv := inverse_volume_contDiffOn_of_ricciFlow_constant_scalar h hU hh hpde hR
  have hkernel : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ) ∞
      (fun p : ℝ × V => heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact heatKernel_contDiffOn_positive_time.contMDiffOn
  have hmap : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) (𝓘(ℝ).prod 𝓘(ℝ, V)) ∞
      (fun p : ℝ × (V × N) => (-p.1, p.2.1)) :=
    contMDiff_fst.neg.prodMk (contMDiff_fst.comp contMDiff_snd)
  have hm : MapsTo (fun p : ℝ × (V × N) => (-p.1, p.2.1))
      (U ×ˢ univ) (Ioi 0 ×ˢ univ) := by
    intro p hp
    change 0 < -p.1 ∧ p.2.1 ∈ (univ : Set V)
    exact ⟨neg_pos.mpr (hneg hp.1), mem_univ _⟩
  have hk := hkernel.comp hmap.contMDiffOn hm
  have hv' := hv.contMDiffOn.comp
    (contMDiffOn_fst : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, V).prod J)) 𝓘(ℝ) ∞
      (fun p : ℝ × (V × N) => p.1) (U ×ˢ univ)) (fun _ hp => hp.1)
  simpa only [Function.comp_def, Pi.mul_apply, div_eq_mul_inv] using! hk.mul hv'

end DifferentialGeometry.Analysis.Parabolic
