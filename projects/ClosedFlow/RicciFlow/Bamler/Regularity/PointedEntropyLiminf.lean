/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.IntegralLiminf
import RicciFlow.Analysis.Heat.Kernel.EuclideanModelEntropy
import RicciFlow.Topology.Order.EventualShiftedLiminf
import RicciFlow.Bamler.Kernel.ExpandingEntropyKernelBound
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Pseudolocality.Compactness.PointedSliceConvergence

/-! # Original Nash entropy at the same pointed Gaussian limit

The actual expanding-reference entropy bound gives a global kernel bound.
A nonnegative shifted entropy density then passes to the SAME pointed slice
by lower semicontinuity. Actual mass and Nash nonpositivity squeeze the
original fixed-scale entropy to zero; no entropy-tail hypothesis is supplied.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- A Gaussian limit of the SAME original kernels forces their original
fixed-scale Nash entropies to converge to zero. Every source potential floor,
integrability, mass and entropy sign is produced from actual compact Ricci
geometry. Exceptional source indices are ignored only through eventual
statements. The slice endpoint is permitted if its genuine convergence is
provided; no such endpoint convergence is asserted by this receiver. -/
theorem tendsto_pointedNashEntropy_zero_of_gaussian_limit
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {Htime : ℝ} {hH : 0 < Htime} (L : ClosedPointedFlowLimit X g Htime hH)
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ} (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    {phi : ℕ → ℕ} (hphi : StrictMono phi) {tau : ℝ} (htau : tau ∈ Ioc 0 Htime)
    (e : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hmetric : Diffeomorph.pullbackMetricCross euclideanMetric e = L.flow (-tau))
    (hconv : ∀ x : L.space.M,
      Tendsto (fun i => K (L.subseq (phi i)) (X.obj (L.subseq (phi i))).basepoint 0
        (L.maps.map (phi i) x) (-tau)) atTop (𝓝 (heatKernel tau (e x)))) :
    Tendsto (fun i => pointedNashEntropy (g (L.subseq (phi i)))
      (K (L.subseq (phi i))) (-tau) 0 (X.obj (L.subseq (phi i))).basepoint)
      atTop (𝓝 0) := by
  classical
  let n : ℝ := Module.finrank ℝ E
  let c : ℝ := n / 2 * Real.log (4 * Real.pi * tau)
  let B : ℝ := entropyKernelWindowBound (Module.finrank ℝ E) Y tau
  let C : ℝ := max 0 (Real.log B + c)
  let Sfun : ℝ → ℝ := shiftedEntropyDensity c C
  let j : ℕ → ℕ := fun i => L.subseq (phi i)
  have hj : StrictMono j := L.strictMono.comp hphi
  let u : ∀ i, (X.obj i).M → ℝ := fun i y => K i (X.obj i).basepoint 0 y (-tau)
  let good : ℕ → Prop := fun i => Icc (-tau) 0 ⊆ J i
  have hgap : -tau < 0 := neg_lt_zero.mpr htau.1
  have hgood : ∀ᶠ i in atTop, good i := by
    filter_upwards [hwindow,
      hRinf.eventually (eventually_ge_atTop (Real.sqrt tau))] with i hi hRi
    have hsq : tau ≤ R i ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg tau) hRi 2
      simpa only [Real.sq_sqrt htau.1.le] using hh
    intro t ht
    exact hi ⟨by linarith [ht.1], ht.2⟩
  have hk (i : ℕ) (hi : good i) : IsEvolvingHeatKernel (g i) (-tau) 0 (K i) :=
    hK i _ _ hgap hi
  have hupos (i : ℕ) (hi : good i) (x : (X.obj i).M) : 0 < u i x :=
    (hk i hi).positive (-tau) 0 le_rfl hgap le_rfl _ x
  have huc (i : ℕ) (hi : good i) : Continuous (u i) :=
    ((hk i hi).smooth.contMDiff_spatial le_rfl hgap le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  have huB : ∀ᶠ i in atTop, ∀ x, u i x ≤ B := by
    filter_upwards [eventually_kernel_abs_le_of_expanding_entropy X g J hflow K hK
      hRinf hwindow hN htau.1 le_rfl] with i hi x
    exact (le_abs_self _).trans (hi tau ⟨le_rfl, le_rfl⟩ x)
  have hCnonneg : 0 ≤ C := le_max_left _ _
  have hSnonneg (i : ℕ) (hi : good i) (hiB : ∀ x, u i x ≤ B)
      (x : (X.obj i).M) : 0 ≤ Sfun (u i x) := by
    have hlog := Real.log_le_log (hupos i hi x) (hiB x)
    have hfloor : 0 ≤ C - c - Real.log (u i x) := by
      have hh : Real.log B + c ≤ C := le_max_right _ _
      linarith
    dsimp only [Sfun, shiftedEntropyDensity]
    nlinarith [mul_nonneg hfloor (hupos i hi x).le]
  let fs : ∀ i, (X.obj i).M → ℝ≥0∞ := fun i x =>
    if good i then ENNReal.ofReal (Sfun (u i x)) else 0
  have hmeas (i : ℕ) : Measurable (fs i) := by
    by_cases hi : good i
    · simp only [fs, ite_eq_left hi]
      exact ((continuous_shiftedEntropyDensity c C).comp (huc i hi)).measurable.ennreal_ofReal
    · simp only [fs, ite_eq_right hi]
      exact measurable_const
  have hselectedGood := hj.tendsto_atTop.eventually hgood
  have hselectedBound := hj.tendsto_atTop.eventually huB
  have ht : -tau ∈ Icc (-Htime) 0 := ⟨by linarith [htau.2], hgap.le⟩
  let Phi := L.sliceMaps (-tau) phi hphi
  obtain ⟨Cg, hCg, _⟩ := L.exists_slice_metric_convergence ht phi hphi
  have hbound (A : Set L.space.M) (_hA : IsCompact A) :
      ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ i in atTop, ∀ x ∈ A,
        fs (j i) (Phi.map i x) ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).bddAbove_image
      (continuous_shiftedEntropyDensity c C).continuousOn
    refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, ?_⟩
    filter_upwards [hselectedGood, hselectedBound] with i hi hiB x _
    simp only [fs, ite_eq_left hi]
    apply ENNReal.ofReal_le_ofReal
    exact hD ⟨u (j i) (Phi.map i x),
      ⟨(hupos (j i) hi _).le, hiB _⟩, rfl⟩
  have hlim (x : L.space.M) :
      Tendsto (fun i => fs (j i) (Phi.map i x)) atTop
        (𝓝 (ENNReal.ofReal (Sfun (heatKernel tau (e x))))) := by
    have hc := ((ENNReal.continuous_ofReal.comp
      (continuous_shiftedEntropyDensity c C)).tendsto (heatKernel tau (e x))).comp
      (hconv x)
    apply hc.congr'
    filter_upwards [hselectedGood] with i hi
    simp only [fs, ite_eq_left hi]
    rfl
  have hliminf := Phi.lintegral_le_liminf_of_locally_bounded Cg hCg fs hmeas hbound hlim
  change (∫⁻ x, ENNReal.ofReal (Sfun (heatKernel tau (e x)))
      ∂riemannianVolumeMeasure I L.space.M (L.flow (-tau))) ≤
    liminf (fun i => ∫⁻ y, fs (j i) y
      ∂riemannianVolumeMeasure I (X.obj (j i)).M (g (j i) (-tau))) atTop at hliminf
  have hGaussian := lintegral_shiftedEntropyDensity_pullback_heatKernel e htau.1 hCnonneg
  rw [hmetric] at hGaussian
  change (∫⁻ x, ENNReal.ofReal (Sfun (heatKernel tau (e x)))
      ∂riemannianVolumeMeasure I L.space.M (L.flow (-tau))) =
    ENNReal.ofReal (n / 2 + C) at hGaussian
  rw [hGaussian] at hliminf
  let b : ℕ → ℝ := fun i =>
    pointedNashEntropy (g (j i)) (K (j i)) (-tau) 0 (X.obj (j i)).basepoint + n / 2
  have hsource : ∀ᶠ i in atTop, 0 ≤ b i + C ∧ b i ≤ n / 2 ∧
      (∫⁻ y, fs (j i) y
        ∂riemannianVolumeMeasure I (X.obj (j i)).M (g (j i) (-tau))) =
          ENNReal.ofReal (b i + C) := by
    filter_upwards [hselectedGood, hselectedBound] with i hi hiB
    let mu := sliceVolume (g (j i)) (-tau)
    let : IsFiniteMeasureOnCompacts mu :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g (j i) (-tau))
    have hui : Integrable (u (j i)) mu :=
      (huc (j i) hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlogi : Integrable (fun y => u (j i) y * Real.log (u (j i) y)) mu :=
      (Real.continuous_mul_log.comp (huc (j i) hi)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmass : (∫ y, u (j i) y ∂mu) = 1 :=
      (hk (j i) hi).mass (-tau) 0 le_rfl hgap le_rfl _
    have hint : Integrable (fun y => Sfun (u (j i) y)) mu :=
      (hui.const_mul (C - c)).sub hlogi
    have hreal : (∫ y, Sfun (u (j i) y) ∂mu) = b i + C := by
      change (∫ y, (C - c) * u (j i) y - u (j i) y * Real.log (u (j i) y) ∂mu) = _
      rw [integral_sub (hui.const_mul _) hlogi, integral_const_mul, hmass, mul_one]
      dsimp only [b, pointedNashEntropy, c, u, mu, n]
      simp only [zero_sub, neg_neg]
      ring
    have hnn : 0 ≤ b i + C := by
      rw [← hreal]
      exact integral_nonneg (hSnonneg (j i) hi hiB)
    have hupper : b i ≤ n / 2 := by
      let D := RealTimeInterval.closed (-tau) 0 hgap.le
      let S : SolutionOn (I := I) (M := (X.obj (j i)).M) D :=
        { base.metric := g (j i) }
      have hS : IsSolutionOn S :=
        ((hflow (j i)).mono hi).isSolutionOn (uniqueDiffOn_Icc hgap)
      have hg : MetricFamilyLocallySmoothOn (g (j i)) (-tau) 0 :=
        metricFamilyLocallySmoothOn_of_locallySmoothOn
          (hflow (j i)).metric_local_extension hi
      have hsign := pointedNashEntropy_nonpos S hS (T := 0) (hk (j i) hi) hg le_rfl
        (fun _ h => h) (fun _ h => h)
        (show tau ∈ Ioc 0 (0 - -tau) from ⟨htau.1, by simp⟩) (X.obj (j i)).basepoint
      have hsign' : pointedNashEntropy (g (j i)) (K (j i)) (-tau) 0
          (X.obj (j i)).basepoint ≤ 0 := by
        simpa only [zero_sub, SolutionOn.family_metric] using! hsign
      dsimp only [b]
      linarith
    refine ⟨hnn, hupper, ?_⟩
    simp only [fs, ite_eq_left hi]
    change (∫⁻ y, ENNReal.ofReal (Sfun (u (j i) y)) ∂mu) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (hSnonneg (j i) hi hiB)), hreal]
  rw [liminf_congr (hsource.mono fun _ hi => hi.2.2)] at hliminf
  have hmean := Filter.tendsto_of_ofReal_add_le_liminf_of_eventually_le
    (hsource.mono fun _ hi => hi.1) hliminf (hsource.mono fun _ hi => hi.2.1)
  simpa only [b, j, add_sub_cancel_right, sub_self] using hmean.sub_const (n / 2)

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
