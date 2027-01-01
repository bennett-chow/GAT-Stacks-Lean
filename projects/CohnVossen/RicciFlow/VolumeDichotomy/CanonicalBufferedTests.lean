/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalCompactTests
import RicciFlow.VolumeDichotomy.UniformMetricReference
import RicciFlow.VolumeDichotomy.ModelPotentialCutoff

/-! # Quantitative retention of mass, moment and metric on one closed row -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- Fixed model compacts give quantitative estimates on every sufficiently
late physical comparison row, simultaneously over the compact time interval. -/
theorem scalar_inner_buffered_tests
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (hdim : Module.finrank ℝ E = 4)
    (n : ℕ) {q h a b : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) (hh : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    (p : M) (hab : a ≤ b) (hwin : Icc a b ⊆ Ioo (-((n : ℝ) + 1)) h)
    {K U : Set M} (hK : IsCompact K) (hcl : IsCompact (closure U))
    {ε : ℝ} (hε : 0 < ε)
    (htail : ∀ t ∈ Icc a b, (transportedPoleMeasure hn μ q h p t).real Kᶜ < ε) :
    let : CompactSpace N := ⟨W.source.closed⟩
    let d := 2 * scalarSourceDepth n q + 1
    ∀ᶠ i in atTop,
      let Φ := W.scalarComparisonMap d V (i - (W.tail d).offset)
      closure U ⊆ Φ.source ∧ ∀ t ∈ Icc a b,
        let G := localSignScaledMetric hn q hq t
        let g' := V.scalarRecanonicalMetric i hq
        let ν := conjugateKernelMeasure g' (V.scalarDiagonalKernel i hq hs) h (Φ p) t
        let u := localSignCenteredPotential hn q (f p) t
        (∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y, G.inner y v v ≤
          4 * (g' t).inner (Φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y v)) ∧
        MeasurableSet (Φ '' K) ∧ ν.real (Φ '' K)ᶜ < 2*ε ∧
        IntegrableOn (fun y => (u (Φ.symm y))^2) (Φ '' U) ν ∧
        (∫ y in Φ '' U, (u (Φ.symm y))^2 ∂ν) ≤
          1 + ∫ x in closure U, (u x)^2 ∂transportedPoleMeasure hn μ q h p t := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let d := 2 * scalarSourceDepth n q + 1
  let Φ := W.scalarComparisonMap d V
  let o' := (W.tail d).offset
  let G := localSignScaledMetric hn q hq
  let cmp := W.scalarKernelComparison n hq hs V
  let u : ℝ → M → ℝ := fun t x => localSignCenteredPotential hn q (f p) t x
  let J := Icc a b
  let l := -((n : ℝ) + 1)
  have ha := hwin (left_mem_Icc.mpr hab)
  have hb := hwin (right_mem_Icc.mpr hab)
  have hqh := hs.trans_lt (half_lt_self hq)
  have hG := scalarBlowupMetric_isSolutionOn hn hq (RealTimeInterval.infiniteOpen q 0 hq)
    (fun _ ht => ht)
  have hflow := nativeRicciFlowOn_of_solutionOn_regular_subset _ hG
    (show Icc l h ⊆ Iio q from fun _ ht => ht.2.trans_lt hqh)
  have hmetric := (hflow.locallySmooth _ ⟨ha.1.le,ha.2.le⟩ _ ⟨hb.1.le,hb.2.le⟩ hab).contMDiffOn
  have hjets := eventually_relative_metric_jets_lt cmp.reference G cmp.extensionMetric hab hmetric
    hcl 0 (fun η hη => (cmp.jets _ hcl 0 η hη).mono fun _ hj t ht =>
      hj t (Ioo_subset_Icc_self (hwin ht))) (show (0:ℝ) < 1/2 by norm_num)
  have hu : ContinuousOn (uncurry u) (J ×ˢ univ) := by
    have hcont := (cutoffCenteredCoordinate_joint_smooth hn hdim hq p (χ := fun _ => 1)
      contDiff_const 1).continuousOn
    have he : cutoffCenteredCoordinate hn q p (fun _ => 1) 1 = u := by
      funext t x
      exact mul_one _
    rw [he] at hcont
    exact hcont.mono (Set.prod_mono (show J ⊆ Iio q from fun t ht => (hwin ht).2.trans hqh)
      Subset.rfl)
  have hmass := W.scalar_inner_compact_tests hLu μ hprob hmin hdim n hq hs hh V p hab hwin
    hK (fun _ _ => 1) continuousOn_const (fun _ _ => zero_le_one) hε
  have hmom := W.scalar_inner_compact_tests hLu μ hprob hmin hdim n hq hs hh V p hab hwin
    hcl (fun t x => (u t x)^2) (by
      have he : uncurry (fun t x => (u t x)^2) = (uncurry u)^2 := by funext z; rfl
      rw [he]
      exact (hu.pow 2).mono (prod_mono Subset.rfl (subset_univ _)))
    (fun _ _ => sq_nonneg _) zero_lt_one
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((hmass.and hmom).and (hjets.and (cmp.agrees _ hcl)))
  filter_upwards [eventually_ge_atTop (o'+k)] with i hi
  let j := i-o'
  have hj : k ≤ j := by dsimp [j]; omega
  have he : o'+j = i := by dsimp [j]; omega
  obtain ⟨⟨hM,hU⟩,hjet,hagree⟩ := hk j hj
  obtain ⟨O,_,hclO,_,hmetricEq⟩ := hagree
  refine ⟨hU.1,?_⟩
  intro t ht
  let g' := V.scalarRecanonicalMetric i hq
  let ν := conjugateKernelMeasure g' (V.scalarDiagonalKernel i hq hs) h (Φ j p) t
  let μ' := transportedPoleMeasure hn μ q h p t
  let : IsProbabilityMeasure μ' := transportedPoleMeasure_probability hn μ hprob q h p t
  have hKern := V.scalarDiagonalKernel_spec i hq hs a ⟨ha.1.le,ha.2.le⟩ h
    ⟨ha.1.le.trans ha.2.le,le_rfl⟩ ha.2.le
  let : IsProbabilityMeasure ν := hKern.isProbabilityMeasure_conjugate ht.1 (hwin ht).2.le le_rfl _
  have him := hK.image_of_continuousOn ((Φ j).contMDiffOn_toFun.continuousOn.mono hM.1)
  have hma := hM.2 t ht
  have hmo := hU.2 t ht
  change |(∫ _ in (Φ j) '' K, (1:ℝ) ∂conjugateKernelMeasure
    (V.scalarRecanonicalMetric (o'+j) hq) _ h (Φ j p) t) - ∫ _ in K, (1:ℝ) ∂μ'| < ε at hma
  rw [he] at hma
  change |(∫ y in (Φ j) '' closure U, (u t ((Φ j).symm y))^2 ∂conjugateKernelMeasure
    (V.scalarRecanonicalMetric (o'+j) hq) _ h (Φ j p) t) -
    ∫ x in closure U, (u t x)^2 ∂μ'| < 1 at hmo
  rw [he] at hmo
  have hcont := (hu.uncurry_left t ht)
  have hc : ContinuousOn (fun y => (u t ((Φ j).symm y))^2) ((Φ j) '' closure U) :=
    ((continuousOn_univ.mp hcont).comp_continuousOn ((Φ j).symm.contMDiffOn_toFun.continuousOn.mono
      (image_subset_iff.mpr fun _ hx => (Φ j).map_source (hU.1 hx)))).pow 2
  have hint := hc.integrableOn_compact (μ := ν) (hcl.image_of_continuousOn
    ((Φ j).contMDiffOn_toFun.continuousOn.mono hU.1))
  refine ⟨?_,him.measurableSet,?_,hint.mono_set (image_mono subset_closure),?_⟩
  · intro y hy v
    have hsmall := hjet t ht y (subset_closure hy) 0 le_rfl
    have hbnd := metricDifference_abs_le (cmp.extensionMetric j t) (G t) (G t) y v v
    rw [mul_assoc,Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at hbnd
    have hemetric := hmetricEq t (Ioo_subset_Icc_self (hwin ht)) y (hclO (subset_closure hy)) v v
    change (cmp.extensionMetric j t).inner y v v = (V.scalarRecanonicalMetric (o'+j) hq t).inner
      ((Φ j) y) _ _ at hemetric
    rw [he] at hemetric
    rw [← hemetric]
    have hscale := mul_le_mul_of_nonneg_right hsmall.le (metric_inner_self_nonneg (G t) y v)
    linarith [neg_le_abs ((cmp.extensionMetric j t).inner y v v - (G t).inner y v v),
      metric_inner_self_nonneg (cmp.extensionMetric j t) y v]
  · simp only [setIntegral_const,smul_eq_mul,mul_one] at hma
    have hmodel := htail t ht
    change μ'.real Kᶜ < ε at hmodel
    rw [measureReal_compl hK.measurableSet,probReal_univ] at hmodel
    change ν.real ((Φ j) '' K)ᶜ < 2*ε
    rw [measureReal_compl him.measurableSet,probReal_univ]
    change |ν.real ((Φ j) '' K) - μ'.real K| < ε at hma
    linarith [(abs_lt.mp hma).1]
  · apply (setIntegral_mono_set hint (Eventually.of_forall (fun y => sq_nonneg _))
      (Eventually.of_forall (fun _ hy => image_mono subset_closure hy))).trans
    linarith [(abs_lt.mp hmo).2]

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
