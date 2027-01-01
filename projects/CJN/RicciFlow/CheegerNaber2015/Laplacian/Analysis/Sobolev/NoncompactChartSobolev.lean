/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactWeakChartDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartLp
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density

/-! Local coordinate Sobolev regularity from actual intrinsic weak gradients. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual metric-gradient coordinate covectors have local L2 integrability. -/
theorem HasWeakRiemannianGradLp.memLp_chart_gradient_component
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    (i : Fin (Module.finrank ℝ E)) :
    MemLp (Chart.chartPushedRaw I a (fun x =>
      g.inner x (G x) (chartBasisVecFiber (I := I) a i x))) 2 (volume.restrict Ω) := by
  obtain ⟨δ, η, _, _, hη, hηc, _, hηone, hηs⟩ :=
    Euclidean.exists_smooth_cutoff_with_neighborhood hΩc (Chart.chartTargetEuclid_isOpen a) hΩs
  let χ := Chart.chartPullback I a η
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := Chart.chartPullback_contMDiff a hη hηc hηs
  obtain ⟨hχc, hχs⟩ := compact_chart_pullback_support a hηc hηs
  let T := trivializationAt E (TangentSpace I) a
  have hχT : tsupport χ ⊆ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet] using hχs
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => χ x • chartBasisVecFiber (I := I) a i x,
      hχ.contMDiffOn.smul_section_of_tsupport T.open_baseSet hχT
        (chartBasisVec_contMDiffOn a i)⟩
  have hXc : HasCompactSupport X := by
    apply hχc.mono'
    intro x hx
    apply subset_tsupport χ
    intro hz
    apply hx
    change χ x • chartBasisVecFiber (I := I) a i x = 0
    rw [hz, zero_smul]
  have hχone (y : V) (hy : y ∈ Ω) :
      χ ((extChartAt I a).symm ((toEuclidean (E := E)).symm y)) = 1 := by
    have hyT : (toEuclidean (E := E)).symm y ∈ (extChartAt I a).target := by
      obtain ⟨z, hz, hzy⟩ := hΩs (subset_closure hy)
      rw [← hzy, ContinuousLinearEquiv.symm_apply_apply]
      exact hz
    have hyM := (extChartAt I a).map_target hyT
    rw [extChartAt_source] at hyM
    change Chart.chartPullback I a η _ = 1
    rw [Chart.chartPullback_apply_of_mem a η hyM, (extChartAt I a).right_inv hyT,
      ContinuousLinearEquiv.apply_symm_apply]
    exact hηone y (Metric.self_subset_cthickening (closure Ω) (subset_closure hy))
  have hm := memLp_chartPushedRaw_of_local_compact g a hΩ.measurableSet hΩc hΩs
    (hG.pairing_memLp_compact hGn X hXc)
  apply hm.ae_eq
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
  rw [Chart.chartPushedRaw_apply_of_mem a _ (hΩs (subset_closure hy)),
    Chart.chartPushedRaw_apply_of_mem a _ (hΩs (subset_closure hy))]
  change g.inner _ (G _) (χ _ • chartBasisVecFiber (I := I) a i _) = _
  rw [hχone y hy, one_smul]

/-- An actual finite-energy intrinsic weak gradient gives canonical H1 membership
on every relatively compact coordinate domain. -/
theorem HasWeakRiemannianGradLp.memW1p_chartPushedRaw_local
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a) :
    DeGiorgi.MemW1p 2 (Chart.chartPushedRaw I a u) Ω := by
  refine ⟨memLp_chartPushedRaw_of_local_compact g a hΩ.measurableSet hΩc hΩs hu, ?_⟩
  intro i
  refine ⟨Chart.chartPushedRaw I a (fun x => g.inner x (G x) (chartBasisVecFiber a i x)),
    hG.memLp_chart_gradient_component hGn a hΩ hΩc hΩs i, ?_⟩
  exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ (subset_closure.trans hΩs)
    (hG.hasWeakPartialDeriv_chartPushedRaw_noncompact hu hGn a i)
/-- The canonical coordinate H1 witness uses the actual metric covector
components of the given intrinsic weak gradient. -/
def HasWeakRiemannianGradLp.chartPushedRawWitness
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a) :
    DeGiorgi.MemW1pWitness 2 (Chart.chartPushedRaw I a u) Ω where
  memLp := memLp_chartPushedRaw_of_local_compact g a hΩ.measurableSet hΩc hΩs hu
  weakGrad y := WithLp.toLp 2 (fun i => Chart.chartPushedRaw I a
    (fun x => g.inner x (G x) (chartBasisVecFiber a i x)) y)
  weakGrad_component_memLp i := hG.memLp_chart_gradient_component hGn a hΩ hΩc hΩs i
  isWeakGrad i := DeGiorgi.HasWeakPartialDeriv.restrict hΩ (subset_closure.trans hΩs)
    (hG.hasWeakPartialDeriv_chartPushedRaw_noncompact hu hGn a i)
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
