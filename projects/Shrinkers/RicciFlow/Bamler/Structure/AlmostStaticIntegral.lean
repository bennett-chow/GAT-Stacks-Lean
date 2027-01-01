/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Geometry.Flow.RicciFlow.ScalarExpectation

/-! # Almost-static Ricci energy as a finite real integral -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The nonnegative Ricci energy equals the finite source integral. Spatial
integrability follows from compactness; temporal integrability is a consequence
of the exact scalar-expectation evolution, including the earliest slab face. -/
theorem staticRicciEnergy_eq_ofReal_integral
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ J.carrier)
    (hε : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) :
    staticRicciEnergy S.base.metric K T ε r p = ENNReal.ofReal (r ^ 2 *
      ∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
        ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
          ∂conjugateKernelMeasure S.base.metric K T p t) := by
  let u := splittingStart T ε r
  let v := splittingEnd T ε r
  let F := fun t x => normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
  let G := fun t => ∫ x, F t x ∂conjugateKernelMeasure S.base.metric K T p t
  obtain ⟨huv, hvT⟩ := splitting_time_order (T := T) hε hε₁ hr
  have hFi (t : ℝ) (ht : t ∈ Icc u v) :
      Integrable (F t) (conjugateKernelMeasure S.base.metric K T p t) := by
    let := hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hvT.le) hTb p
    have hc : Continuous (F t) :=
      (Tensor.RSTensor.normSq0S_smooth (S.base.metric t) (metricRicci (S.base.metric t))).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGi : IntegrableOn G (Icc u v) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mp
      (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
        has huv.le hvT.le hTb hcarrier p).1
  have hnn (t : ℝ) : 0 ≤ G t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have he : (∫ t in Icc u v, G t) = ∫ t in u..v, G t := by
    rw [intervalIntegral.integral_of_le huv.le, integral_Icc_eq_integral_Ioc]
  unfold staticRicciEnergy
  rw [ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  calc
    _ = ∫⁻ t in Icc u v, ENNReal.ofReal (G t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (ofReal_integral_eq_lintegral_ofReal (hFi t ht)
        (Filter.Eventually.of_forall (fun x => normSq0S_nonneg _ _ _ _))).symm
    _ = ENNReal.ofReal (∫ t in Icc u v, G t) :=
      (ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hnn)).symm
    _ = _ := congrArg ENNReal.ofReal he

end RicciFlow.Bamler.Structure
