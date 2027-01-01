/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ComparisonCompactTest
import RicciFlow.VolumeDichotomy.CanonicalKernelBuffer
import RicciFlow.VolumeDichotomy.CandidateFixedWeakRows

/-! # Weighted compact tests on the original closed inner rows -/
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
namespace CandidateCanonicalLimitWitness

/-- Uniform transfer of compact mass and continuous nonnegative weights from
the transported stochastic model to the actual kernel at the image pole.
The approximation can use closed compacts with arbitrary boundary. -/
theorem scalar_inner_compact_tests
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (hdim : Module.finrank ℝ E = 4)
    (n : ℕ) {q h a b : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) (hh : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    (p : M) (hab : a ≤ b) (hwin : Icc a b ⊆ Ioo (-((n : ℝ) + 1)) h)
    {C : Set M} (hC : IsCompact C) (w : ℝ → M → ℝ)
    (hw : ContinuousOn (uncurry w) (Icc a b ×ˢ C)) (hw₀ : ∀ t x, 0 ≤ w t x)
    {ε : ℝ} (hε : 0 < ε) :
    let : CompactSpace N := ⟨W.source.closed⟩
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    ∀ᶠ j in atTop, C ⊆ (Φ j).source ∧ ∀ t ∈ Icc a b,
      let i := (W.tail d).offset + j
      let ν := conjugateKernelMeasure (V.scalarRecanonicalMetric i hq)
        (V.scalarDiagonalKernel i hq hs) h (Φ j p) t
      |(∫ y in (Φ j) '' C, w t ((Φ j).symm y) ∂ν) -
        ∫ x in C, w t x ∂transportedPoleMeasure hn μ q h p t| < ε := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let d := 2 * scalarSourceDepth n q + 1
  let l := -((n : ℝ) + 1)
  let Φ := W.scalarComparisonMap d V
  let G := localSignScaledMetric hn q hq
  let cmp := W.scalarKernelComparison n hq hs V
  let R := cmp.reference
  let m := riemannianVolumeMeasure 𝓘(ℝ, E) M R
  let : IsLocallyFiniteMeasure m := riemannianVolumeMeasure_isLocallyFiniteMeasure R
  let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) hq hs
  have hqh : h < q := hs.trans_lt (half_lt_self hq)
  have hlh : l < h := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha := hwin (left_mem_Icc.mpr hab)
  have hb := hwin (right_mem_Icc.mpr hab)
  have hG := scalarBlowupMetric_isSolutionOn hn hq (RealTimeInterval.infiniteOpen q 0 hq)
    (fun _ ht => ht)
  have hflow := nativeRicciFlowOn_of_solutionOn_regular_subset _ hG
    (show Icc l h ⊆ Iio q from fun _ ht => ht.2.trans_lt hqh)
  obtain ⟨L,A,hL,hA,href,hvol⟩ := exists_compact_reference_volume_bounds R G hab
    (hflow.locallySmooth _ ⟨ha.1.le,ha.2.le⟩ _ ⟨hb.1.le,hb.2.le⟩ hab).contMDiffOn hC
  obtain ⟨k,hk,hraw⟩ := W.scalar_inner_kernel_uniform hLu μ hprob hmin n hq hs hh V p
  have hkcont := hk.fundamental.smooth.continuousOn.mono (Set.prod_mono hwin (subset_univ C))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn hkcont
  obtain ⟨F,hF⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn hw
  let F' := max 0 F
  have hweight (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ C) : |w t x| ≤ F' :=
    (hF (t,x) ⟨ht,hx⟩).trans (le_max_right ..)
  let δ := ε / (F' * m.real C + 1)
  have hF' : 0 ≤ F' := le_max_left ..
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have herr : F' * δ * m.real C < ε := calc
    _ = δ * (F' * m.real C) := by ring
    _ < δ * (F' * m.real C + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)
  have hd := eventually_kernel_times_volumeDensity_difference_le hdim R G cmp.extensionMetric hC
    (Icc a b) (fun η hη => (cmp.jets C hC 0 η hη).mono fun j hj t ht =>
      hj t (Ioo_subset_Icc_self (hwin ht))) hL hA (le_max_left 0 B) hvol href k
      (fun j t x => K j (Φ j p) h (Φ j x) t)
      (fun t ht x hx => (hB (t,x) ⟨ht,hx⟩).trans (le_max_right ..))
      (fun ε hε => (hraw C hC a b hwin ε hε).mono fun _ hj t ht x hx => (hj t ht x hx).le) hδ
  filter_upwards [hd,cmp.agrees C hC] with j hdj hj
  obtain ⟨U,hU,hCU,hUs,hmetric⟩ := hj
  refine ⟨hCU.trans hUs,?_⟩
  intro t ht
  let i := (W.tail d).offset+j
  let g' := V.scalarRecanonicalMetric i hq
  have hK := V.scalarDiagonalKernel_spec i hq hs a ⟨ha.1.le,ha.2.le⟩ h
    ⟨hlh.le,le_rfl⟩ ha.2.le
  have ht' := hwin ht
  let ρ := fun y : N => (K j (Φ j p) h y t).toNNReal
  have hρ : Continuous ρ := continuous_real_toNNReal.comp
    ((hK.smooth.contMDiff_spatial ht.1 ht'.2 le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hv (y : N) : (ρ y : ℝ) = K j (Φ j p) h y t :=
    Real.coe_toNNReal _ (hK.positive t h ht.1 ht'.2 le_rfl _ _).le
  have hν : conjugateKernelMeasure g' (K j) h (Φ j p) t =
      (riemannianVolumeMeasure 𝓘(ℝ, E) N (g' t)).withDensity (fun y => (ρ y : ℝ≥0∞)) := by
    rw [conjugateKernelMeasure_of_lt _ _ ht'.2]
    rfl
  have hw' := hw.uncurry_left t ht
  have him := comparison_compact_test_integral (Φ j) R (cmp.extensionMetric j t) (g' t)
    ⟨U,hU⟩ hUs (hmetric t (Ioo_subset_Icc_self ht')) hC hCU ρ hρ (w t) hw' (hw₀ t)
  rw [← hν] at him
  simp only [hv] at him
  change |(∫ y in (Φ j) '' C, w t ((Φ j).symm y) ∂conjugateKernelMeasure g' (K j) h (Φ j p) t) -
    ∫ x in C, w t x ∂transportedPoleMeasure hn μ q h p t| < ε
  rw [him,hk.test_integral R t ht' (w t) hC.measurableSet]
  apply lt_of_le_of_lt _ herr
  apply compact_kernel_integral_error_le m hC.measure_lt_top (w t)
  · exact (hw'.mul (((hk.fundamental.continuous_slice ht').mul
      (riemannianVolumeDensity_contMDiff R _).continuous).continuousOn)).integrableOn_compact hC
  · have hΦ := (Φ j).contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs)
    have hρ' := (NNReal.continuous_coe.comp hρ).comp_continuousOn hΦ
    simp only [Function.comp_def,hv] at hρ'
    exact (hw'.mul (hρ'.mul
      (riemannianVolumeDensity_contMDiff R _).continuous.continuousOn)).integrableOn_compact hC
  · exact hweight t ht
  · exact hdj t ht

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
