/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence

/-! # Weighted energy on the prescribed chart maps

Pull back any nonnegative observable on the closed rows with their true
point kernels. The Jacobian, observable and scalar density are evaluated
on the same maps and subsequence. Fatou gives a lower bound for every
measurable chart set, including ones with positive boundary mass.
-/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A weighted observable on a regular limit slice is bounded in integral
by the lower limit of the global integrals on its presenting closed rows.
Both convergence inputs use precisely the maps of the metric comparison. -/
theorem original_weighted_chart_energy_le_liminf
    {t : ℝ} (ht : t < h) (s : ℕ → ℕ) (hs : StrictMono s)
    (e : ℕ → M → N) (hd : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (s i) t) (e i) (hd i)) g g)
    (A : ℕ → N → ℝ) (ham : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (u w : M → ℝ) {B : Set M} (hB : MeasurableSet B)
    (hu : ∀ x ∈ B, Tendsto (fun i => A i (e i x)) atTop (𝓝 (u x)))
    (hw : ∀ x ∈ B, Tendsto (fun i => P.sliceKernelDensity t (s i) (e i x)) atTop (𝓝 (w x))) :
    ∫⁻ x in B, ENNReal.ofReal (w x * u x) ∂riemannianVolumeMeasure (𝓡 d) M g ≤
      liminf (fun i => ∫⁻ y, ENNReal.ofReal (A i y) ∂P.sliceKernel t (s i)) atTop := by
  classical
  let : BorelSpace M := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  let G (i : ℕ) := localPullMetric (P.metric (s i) t) (e i) (hd i)
  let J (i : ℕ) := riemannianVolumeDensity g (G i)
  let k (i : ℕ) := P.sliceKernelDensity t (s i)
  let ν := riemannianVolumeMeasure (𝓡 d) M g
  let F (i : ℕ) (x : M) := if Continuous (k i) then
    ENNReal.ofReal (J i x * (k i (e i x) * A i (e i x))) else 0
  have hm (i : ℕ) : Measurable (F i) := by
    by_cases hk : Continuous (k i)
    · simp only [F, ite_eq_left hk]
      exact (((riemannianVolumeDensity_contMDiff g (G i)).continuous.measurable.mul
        ((hk.measurable.comp (hd i).contMDiff.continuous.measurable).mul
          ((ham i).comp (hd i).contMDiff.continuous.measurable))).ennreal_ofReal)
    · simpa only [F, ite_eq_right hk] using
        (measurable_const : Measurable (fun _ : M => (0 : ℝ≥0∞)))
  have hcont := P.eventually_continuous_sliceKernelDensity ht s hs
  have hpt (x : M) (hx : x ∈ B) :
      Tendsto (fun i => F i x) atTop (𝓝 (ENNReal.ofReal (w x * u x))) := by
    have hhg : Tendsto (fun j => metricDerivNorm 0 (G j) g g x) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro δ hδ
      obtain ⟨n, hn⟩ := hg {x} isCompact_singleton 0 δ hδ
      refine ⟨n, fun j hj => ?_⟩
      have hnn : 0 ≤ metricDerivNorm 0 (G j) g g x := Real.sqrt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact (derivNorm_le_sup isCompact_singleton (le_refl 0) _ _ g (mem_singleton x)).trans_lt
        (hn j hj)
    have hJ := tendsto_riemannianVolumeDensity_of_metricDerivNorm G g g x hhg
    have HH := ENNReal.tendsto_ofReal (hJ.mul ((hw x hx).mul (hu x hx)))
    simp only [one_mul] at HH
    exact HH.congr' (hcont.mono fun i hk => by
      simp only [F, ite_eq_left (show Continuous (k i) from hk), J, k])
  have hint : ∀ᶠ i in atTop, ∫⁻ x in B, F i x ∂ν ≤
      ∫⁻ y, ENNReal.ofReal (A i y) ∂P.sliceKernel t (s i) := by
    filter_upwards [hcont] with i hk
    let f (y : N) := ENNReal.ofReal (k i y) * ENNReal.ofReal (A i y)
    have hfm : Measurable f := hk.measurable.ennreal_ofReal.mul (ham i).ennreal_ofReal
    have hopen := _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hd i).contMDiff.continuous (hi i) (hd i).isOpenMap
    have hB' := hopen.measurableEmbedding.measurableSet_image' hB
    have him := DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
      (G i) (P.metric (s i) t) (e i) (hd i) (hi i)
      (fun _ _ _ => localPullMetric_inner _ _ _ _ _ _) B f
    rw [riemannianVolumeMeasure_eq_withDensity g (G i),
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (riemannianVolumeDensity_contMDiff g (G i)).continuous.measurable.ennreal_ofReal
        (show Measurable (fun x => f (e i x)) from
          hfm.comp (hd i).contMDiff.continuous.measurable) hB] at him
    calc
      _ = ∫⁻ y in (e i) '' B, ENNReal.ofReal (A i y) ∂P.sliceKernel t (s i) := by
        rw [P.sliceKernel_eq_withDensity ht, setLIntegral_withDensity_eq_setLIntegral_mul _
          hk.measurable.ennreal_ofReal (ham i).ennreal_ofReal hB']
        refine Eq.trans ?_ him.symm
        apply setLIntegral_congr_fun hB
        intro x _
        simp only [F, ite_eq_left (show Continuous (k i) from hk), f, Pi.mul_apply,
          ENNReal.ofReal_mul (riemannianVolumeDensity_pos g (G i) x).le,
          ENNReal.ofReal_mul' (ha i _), J]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc
    _ = ∫⁻ x in B, liminf (fun i => F i x) atTop ∂ν :=
      lintegral_congr_ae ((ae_restrict_mem (μ := ν) hB).mono fun x hx => (hpt x hx).liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' (fun i => (hm i).aemeasurable)
    _ ≤ _ := liminf_le_liminf hint

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
