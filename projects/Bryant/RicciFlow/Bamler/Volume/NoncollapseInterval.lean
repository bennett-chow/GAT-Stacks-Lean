/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Original curvature radius and Nash entropy produce ball noncollapse -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Volume
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same original flow and kernel give a positive volume coefficient at every
admitted smaller scale. All analytic and scalar inputs are derived. -/
theorem volume_ball_ge_of_curvatureRadius_and_entropy_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hD : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {t τ q Y : ℝ} (hq : 0 < q) (hscale : q ^ 2 ≤ τ)
    (hslab : Icc (t - τ) t ⊆ D.carrier) (hn : 0 < Module.finrank ℝ E) (x : M)
    (hradius : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * q) < curvatureRadius S x t)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (t - τ) t x) :
    noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-Y) *
      q ^ Module.finrank ℝ E ≤
        (sliceVolume S.base.metric t).real (riemannianBallOf (S.base.metric t) x q) := by
  have hτ : 0 < τ := (sq_pos_of_pos hq).trans_le hscale
  have ha : t - τ < t := by linarith
  have ht : t ∈ D.carrier := hslab ⟨ha.le,le_rfl⟩
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hD ha hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hKs := hK (t - τ) t ha hslab
  have hreg : Ioo (t - τ) t ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKs.preconnectedSpace ha
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  have hnR : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hqR : q ≤ (Module.finrank ℝ E : ℝ) * q := by nlinarith
  have hb := isCurvatureRadius_of_lt S (mul_pos hnR hq) hradius
  have hscalar (y : M) (hy : y ∈ riemannianBallOf (S.base.metric t) x q) :
      metricScalarAt (S.base.metric t) y ≤ q⁻¹ ^ 2 := by
    have hyR : y ∈ riemannianBallOf (S.base.metric t) x ((Module.finrank ℝ E : ℝ)*q) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal hqR)
    have hcurv : curvDerivNorm 0 (S.base.metric t) y ≤
        ((Module.finrank ℝ E : ℝ)*q)⁻¹ ^ 2 := by
      change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) ≤ _
      have htime : |t-t| ≤ ((Module.finrank ℝ E : ℝ) * q)^2 := by
        simpa only [sub_self, abs_zero] using sq_nonneg ((Module.finrank ℝ E : ℝ) * q)
      exact hb.2 t ht htime y hyR
    calc
      _ ≤ |metricScalarAt (S.base.metric t) y| := le_abs_self _
      _ ≤ (Module.finrank ℝ E : ℝ)^2 * curvDerivNorm 0 (S.base.metric t) y :=
        abs_scalar_le_curvDerivNorm _ _
      _ ≤ (Module.finrank ℝ E : ℝ)^2 * (((Module.finrank ℝ E : ℝ)*q)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hcurv (sq_nonneg _)
      _ = q⁻¹ ^ 2 := by field_simp [hnR.ne', hq.ne']
  have hm := pointedNashEntropy_antitoneOn_scale S hS hKs hg le_rfl hreg hslab hn x
  have hNs : -Y ≤ pointedNashEntropy S.base.metric K (t - q ^ 2) t x :=
    hN.trans (hm ⟨sq_pos_of_pos hq,by linarith⟩ ⟨hτ,by linarith⟩ hscale)
  have hv := volume_ball_ge_entropy_of_scalar_le S hS hKs hg hreg hslab hq
    (by linarith) le_rfl hn x hscalar
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNs)
      (noncollapseVolumeConstant_pos (Module.finrank ℝ E)).le)
    (pow_pos hq _).le).trans hv
end RicciFlow.Bamler.Volume
