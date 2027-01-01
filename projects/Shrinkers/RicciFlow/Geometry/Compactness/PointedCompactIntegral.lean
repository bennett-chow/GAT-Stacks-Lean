/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume

/-! # Fixed signed test integrals under the same pointed metric convergence -/
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (X.obj k).M := borel (X.obj k).M
private local instance (k : ℕ) : BorelSpace (X.obj k).M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- Signed integrals of the original nonpositive densities converge on images
of one fixed compact set through the same pointed maps. No moving-ball boundary
regularity or global mass convergence is needed. -/
theorem tendsto_setIntegral_image_nonpos_density
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (C : MetricConvergenceData Phi)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n)
    {K : Set P.M} (hK : IsCompact K)
    (v : ∀ i, (X.obj i).M → ℝ) (vLim : P.M → ℝ)
    (hv : ∀ i, Continuous (v i)) (hvLim : Continuous vLim)
    (hv0 : ∀ i x, v i x ≤ 0)
    (hconv : TendstoLocallyUniformly (fun n x => v (subseq n) (Phi.map n x)) vLim atTop) :
    Tendsto (fun n => ∫ y in Phi.map n '' K, v (subseq n) y
      ∂riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric)
      atTop (𝓝 (∫ x in K, vLim x ∂riemannianVolumeMeasure I P.M P.metric)) := by
  have hvLim0 (x : P.M) : vLim x ≤ 0 :=
    le_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
      (Eventually.of_forall fun n => hv0 (subseq n) (Phi.map n x))
  have hunif : TendstoUniformlyOn (fun n x => -v (subseq n) (Phi.map n x))
      (fun x => -vLim x) atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      hconv.neg.tendstoLocallyUniformlyOn
  obtain ⟨A, hA⟩ := hK.bddAbove_image hvLim.neg.continuousOn
  let B : ℝ≥0∞ := ENNReal.ofReal (max A 0 + 1)
  have hb : ∀ᶠ n in atTop, ∀ x ∈ K,
      ENNReal.ofReal (-v (subseq n) (Phi.map n x)) ≤ B := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one] with n hn
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hd : |-v (subseq n) (Phi.map n x) - -vLim x| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hn x hx
    have hxA := hA ⟨x, hx, rfl⟩
    dsimp at hxA
    linarith [le_abs_self (-v (subseq n) (Phi.map n x) - -vLim x), le_max_left A (0 : ℝ)]
  have hl (x : P.M) (_hx : x ∈ K) :
      Tendsto (fun n => ENNReal.ofReal (-v (subseq n) (Phi.map n x))) atTop
        (𝓝 (ENNReal.ofReal (-vLim x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hconv.neg.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
  have hlim := Phi.tendsto_setLIntegral_image C hcanonical hK
    (fun i x => ENNReal.ofReal (-v i x)) (fun i => (hv i).measurable.neg.ennreal_ofReal)
    (show B ≠ ⊤ from ENNReal.ofReal_ne_top) hb hl
  let μ := riemannianVolumeMeasure I P.M P.metric
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hi : IntegrableOn (fun x => -vLim x) K μ :=
    hvLim.neg.continuousOn.integrableOn_compact hK
  have hn : ∀ᵐ x ∂μ.restrict K, 0 ≤ -vLim x :=
    Eventually.of_forall fun x => neg_nonneg.mpr (hvLim0 x)
  have hfin : (∫⁻ x in K, ENNReal.ofReal (-vLim x) ∂μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_ne_top
  have hreal := (ENNReal.tendsto_toReal hfin).comp hlim
  have heqLim : (∫⁻ x in K, ENNReal.ofReal (-vLim x) ∂μ).toReal =
      -(∫ x in K, vLim x ∂μ) := by
    rw [← integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
    exact integral_neg _
  have heqSeq : ∀ᶠ n in atTop,
      (∫⁻ y in Phi.map n '' K, ENNReal.ofReal (-v (subseq n) y)
        ∂riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric).toReal =
      -(∫ y in Phi.map n '' K, v (subseq n) y
        ∂riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric) := by
    obtain ⟨N, hN⟩ := Phi.source_subset hK
    filter_upwards [eventually_ge_atTop N] with n hnN
    let ν := riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric
    let : IsFiniteMeasureOnCompacts ν :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (X.obj (subseq n)).metric
    have him : IsCompact (Phi.map n '' K) := hK.image_of_continuousOn
      ((Phi.partialDiffeomorph n).contMDiffOn_toFun.continuousOn.mono (hN n hnN))
    have hni : IntegrableOn (fun y => -v (subseq n) y) (Phi.map n '' K) ν :=
      (hv (subseq n)).neg.continuousOn.integrableOn_compact him
    have hnn : ∀ᵐ y ∂ν.restrict (Phi.map n '' K), 0 ≤ -v (subseq n) y :=
      Eventually.of_forall fun y => neg_nonneg.mpr (hv0 (subseq n) y)
    rw [← integral_eq_lintegral_of_nonneg_ae hnn hni.aestronglyMeasurable]
    exact integral_neg _
  rw [heqLim] at hreal
  have hh := hreal.congr' heqSeq
  simpa only [neg_neg] using hh.neg

end RicciFlow.Geometry.Compactness
