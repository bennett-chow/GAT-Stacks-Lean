/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.CartesianDeterminant
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Completeness
import DifferentialGeometry.Geometry.Measure.OpenRestriction
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Riemannian measure in the global Schwarzschild coordinates -/

noncomputable section

open Bundle Manifold Set Matrix Module MeasureTheory
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild

abbrev flatMetric := (euclideanMetric (E := Model)).restrictOpen chartDomain

def volumeFactor (m : ℝ) (z : Model) : ℝ := (cartRadius m z)^2 / ‖polarL z‖^3

theorem measurable_volumeFactor (m : ℝ) : Measurable (volumeFactor m) :=
  ((contDiff_cartRadius m).continuous.measurable.pow_const 2).div
    ((polarL.continuous.norm.measurable).pow_const 3)

private def fiberForm (G : Form) : LinearMap.BilinForm ℝ Model :=
  (ContinuousLinearMap.coeLM ℝ).comp G.toLinearMap

private theorem gram_change (c : Basis CartIndex ℝ Model) (G : Form) :
    (Matrix.of (fun i j => G (c i) (c j))).det =
      (cartBasis.toMatrix c).det^2 *
        (Matrix.of (fun i j => G (cartBasis i) (cartBasis j))).det := by
  have h := congrArg Matrix.det
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix cartBasis c (fiberForm G))
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at h
  have hG (b : Basis CartIndex ℝ Model) :
      (LinearMap.BilinForm.toMatrix b) (fiberForm G) = Matrix.of (fun i j => G (b i) (b j)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hG,hG] at h
  rw [← h]
  ring

private def cartIndexEquiv : CartIndex ≃ Fin (Module.finrank ℝ Model) :=
  Fintype.equivFinOfCardEq (by rw [model_finrank]; decide)

private def frame (z : chartDomain) : Basis CartIndex ℝ Model :=
  (chartBasisFamily (I := 𝓘(ℝ, Model)) z (mem_chart_source Model z)).reindex cartIndexEquiv.symm

private theorem frame_apply (z : chartDomain) (i : CartIndex) :
    frame z i = chartBasisVecFiber (I := 𝓘(ℝ, Model)) z (cartIndexEquiv i) z := by
  exact ((chartBasisFamily (I := 𝓘(ℝ, Model)) z
    (mem_chart_source Model z)).reindex_apply cartIndexEquiv.symm i).trans
    (chartBasisFamily_apply z (mem_chart_source Model z) _)

private theorem det_chartGram (g : SmoothRiemannianMetric 𝓘(ℝ, Model) chartDomain)
    (z : chartDomain) :
    (chartGramMatrix g z z).det = (cartBasis.toMatrix (frame z)).det^2 *
      (Matrix.of (fun i j => g.inner z (cartBasis i) (cartBasis j))).det := by
  refine Eq.trans ?_ (gram_change (frame z) (g.inner z))
  rw [← Matrix.det_submatrix_equiv_self cartIndexEquiv (chartGramMatrix g z z)]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,chartGramMatrix_apply,frame_apply,Matrix.of_apply]
  rfl

theorem chartGram_det_ratio {m : ℝ} (hm : 0 < m) (z : chartDomain) :
    (chartGramMatrix (metric m hm) z z).det =
      (chartGramMatrix flatMetric z z).det * ((cartRadius m z.val)^4 / (polarSq z.val)^3) := by
  have hf : (Matrix.of (fun i j => flatMetric.inner z (cartBasis i) (cartBasis j))) = 1 := by
    ext i j
    exact (cartBasis_inner i j).trans Matrix.one_apply.symm
  rw [det_chartGram,det_chartGram flatMetric,hf,Matrix.det_one,mul_one]
  simp only [metric_inner]
  rw [det_cartGram hm]

theorem riemannianVolumeDensity_eq {m : ℝ} (hm : 0 < m) (z : chartDomain) :
    riemannianVolumeDensity flatMetric (metric m hm) z = volumeFactor m z.val := by
  have hflat := chartGramMatrix_det_pos flatMetric z (mem_chart_source Model z)
  have hrad := cartRadius_pos hm z.val
  have hpol : 0 < polarSq z.val := z.property
  have hs : Real.sqrt ((cartRadius m z.val)^4 / (polarSq z.val)^3) = volumeFactor m z.val := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by unfold volumeFactor; positivity)).mp
    rw [Real.sq_sqrt (by positivity),polarSq_eq]
    unfold volumeFactor
    ring
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ z (mem_chart_source Model z)]
  unfold chartDensity
  rw [chartGram_det_ratio hm,Real.sqrt_mul hflat.le,hs]
  field_simp [(Real.sqrt_pos.mpr hflat).ne']

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

abbrev metricVolume {m : ℝ} (hm : 0 < m) :=
  riemannianVolumeMeasure 𝓘(ℝ, Model) chartDomain (metric m hm)

private theorem euclidean_volume_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [mW : MeasurableSpace W] [hW : BorelSpace W] (s : Set W) :
    (riemannianVolumeMeasure 𝓘(ℝ,W) W (euclideanMetric (E := W))) s = (volume : Measure W) s := by
  cases hW.measurable_eq
  rw [riemannianVolumeMeasure_euclideanMetric]

theorem flatVolume_map :
    Measure.map (Subtype.val : chartDomain → Model)
      (riemannianVolumeMeasure 𝓘(ℝ, Model) chartDomain flatMetric) =
      (volume : Measure Model).restrict (chartDomain : Set Model) := by
  ext s hs
  rw [Measure.map_apply continuous_subtype_val.measurable hs,Measure.restrict_apply hs]
  have hK : @MeasurableSet Model (borel Model) (s ∩ chartDomain) := by
    rw [← BorelSpace.measurable_eq (α := Model)]
    exact hs.inter chartDomain.isOpen.measurableSet
  have he := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage
    (euclideanMetric (E := Model)) chartDomain hK inter_subset_right
  rw [euclidean_volume_apply] at he
  have hpre : (Subtype.val : chartDomain → Model) ⁻¹' (s ∩ chartDomain) = Subtype.val ⁻¹' s :=
    Set.ext fun z => and_iff_left z.property
  rwa [hpre] at he

theorem metricVolume_map {m : ℝ} (hm : 0 < m) :
    Measure.map (Subtype.val : chartDomain → Model) (metricVolume hm) =
      ((volume : Measure Model).restrict (chartDomain : Set Model)).withDensity
        (fun z => ENNReal.ofReal (volumeFactor m z)) := by
  ext s hs
  rw [Measure.map_apply continuous_subtype_val.measurable hs,withDensity_apply _ hs,
    ← flatVolume_map,setLIntegral_map hs ((measurable_volumeFactor m).ennreal_ofReal)
      continuous_subtype_val.measurable]
  rw [metricVolume,riemannianVolumeMeasure_eq_withDensity flatMetric (metric m hm),
    withDensity_apply _ (continuous_subtype_val.measurable hs)]
  exact setLIntegral_congr_fun (continuous_subtype_val.measurable hs) (fun x _ =>
    congrArg ENNReal.ofReal (riemannianVolumeDensity_eq hm x))

end DifferentialGeometry.Schwarzschild
