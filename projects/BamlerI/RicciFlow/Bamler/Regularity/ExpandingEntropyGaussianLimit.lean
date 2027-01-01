/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.ExpandingEntropyEuclideanLimit
import RicciFlow.Bamler.Regularity.ScaleKernelMoments
import RicciFlow.Bamler.Kernel.ExpandingEntropyKernelBound
import RicciFlow.Analysis.Heat.Evolving.PointedKernelLimit
import RicciFlow.Analysis.Heat.Evolving.PointedKernelMass
import RicciFlow.Analysis.Heat.Evolving.PointedKernelSecondMoment
import RicciFlow.Analysis.Heat.Kernel.EuclideanModelGaussian
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross

/-!
# Gaussian convergence of the original kernels on the same pointed limit

Expanding source curvature and original-reference entropy bounds produce one
stationary Euclidean identification of the given geometric limit. A single
kernel extraction has actual mass one, vanishing-scale second moments and
global bounds on positive-time slabs. Its actual conjugate equation therefore
identifies that same density as the standard Gaussian. No density, Gaussian,
entropy convergence or new geometric limit is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Pseudolocality.Compactness
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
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

/-- The original kernels converge to the actual Gaussian through ONE
subsequence of the SAME pointed maps and ONE pointed Euclidean isometry
valid at all closed times. Actual source geometry produces every analytic
input of Gaussian identification. The geometric limit is an honest input;
no kernel or density limit is supplied. -/
theorem exists_gaussian_kernel_limit_of_expanding_entropy
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, IsRicciFlowOn (g i) (J i))
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    (hfixed : ∀ i, Icc (-T) 0 ⊆ J i)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ}
    (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    (hRm : ∀ᶠ i in atTop, ∀ t ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i t) y ≤ (R i)⁻¹ ^ 2) :
    ∃ e : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      e L.space.basepoint = 0 ∧
      (∀ t ∈ Icc (-T) 0, Diffeomorph.pullbackMetricCross euclideanMetric e = L.flow t) ∧
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        TendstoLocallyUniformlyOn
          (fun n z => K (L.subseq (phi n)) (X.obj (L.subseq (phi n))).basepoint 0
            (L.maps.map (phi n) z.2) (-z.1))
          (fun z => heatKernel z.1 (e z.2)) atTop (Ioo 0 T ×ˢ univ) ∧
        ∀ Q, Q ⊆ Ioo 0 T ×ˢ univ → IsCompact Q → TendstoUniformlyOn
          (fun n z => K (L.subseq (phi n)) (X.obj (L.subseq (phi n))).basepoint 0
            (L.maps.map (phi n) z.2) (-z.1))
          (fun z => heatKernel z.1 (e z.2)) atTop Q := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hRF (i : ℕ) : IsRicciFlowOn (g i) (Icc (-T) 0) :=
    (hflow i).mono (hfixed i)
  have hS (i : ℕ) : IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) :=
    (hRF i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  have hKfixed (i : ℕ) : IsEvolvingHeatKernel (g i) (-T) 0 (K i) :=
    hK i _ _ (neg_lt_zero.mpr hT) (hfixed i)
  obtain ⟨e, hebase, hemetric⟩ :=
    exists_stationary_euclidean_model_of_expanding_entropy L J hflow hterminal K hK
      hR hRinf hwindow hN hRm
  obtain ⟨phi, v, hphi, hv, hv0, hlocal, hcompact, _, heq⟩ :=
    exists_pointed_kernel_smooth_limit L hS hn K hKfixed
  have hem : Diffeomorph.pullbackMetricCross euclideanMetric e = L.space.metric :=
    (hemetric 0 ⟨by linarith, le_rfl⟩).trans L.terminal
  have hstat (tau : ℝ) (htau : tau ∈ Ioo 0 T) :
      L.flow (-tau) = L.space.metric :=
    (hemetric (-tau) ⟨by linarith [htau.2], by linarith [htau.1]⟩).symm.trans hem
  have hscalar (x : L.space.M) : metricScalarAt L.space.metric x = 0 := by
    rw [← hem, metricScalar_cross, Geometry.euclideanMetric_scalarCurvature]
  have hsp (tau : ℝ) (htau : tau ∈ Ioo 0 T) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (fun x => v (tau, x)) :=
    (hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨htau, mem_univ x⟩)).of_le (by simp)
  have hheat (tau : ℝ) (htau : tau ∈ Ioo 0 T) (x : L.space.M) :
      HasDerivAt (fun r => v (r, x))
        (laplacian (LeviCivita L.space.metric) L.space.metric (fun y => v (tau, y)) x)
        tau := by
    simpa only [hstat tau htau, hscalar, zero_mul, sub_zero] using heq tau htau x
  have hmass := L.kernel_limit_mass_eq_one hRF K hKfixed hphi hv.continuousOn hcompact
  have hm (tau : ℝ) (htau : tau ∈ Ioo 0 T) :
      (∫⁻ x, ENNReal.ofReal (v (tau, x))
        ∂riemannianVolumeMeasure I L.space.M L.space.metric) = 1 := by
    simpa only [hstat tau htau] using hmass tau htau
  have hsource := eventually_kernel_secondMoment_le_all_small_scales X g J hflow K hK
    hR hRinf hwindow hRm T hT
  have hselected := (L.strictMono.comp hphi).tendsto_atTop.eventually hsource
  have hmoment (tau : ℝ) (htau : tau ∈ Ioo 0 T) :
      (∫⁻ y, riemannianEDistOf L.space.metric L.space.basepoint y ^ 2 *
        ENNReal.ofReal (v (tau, y)) ∂riemannianVolumeMeasure I L.space.M L.space.metric) ≤
          ENNReal.ofReal (scaleKernelSecondMomentConstant (Module.finrank ℝ E) * tau) := by
    have h := L.kernel_limit_secondMoment_le K hKfixed hphi hv.continuousOn hcompact htau
      (hselected.mono fun i hi => hi tau ⟨htau.1, htau.2.le⟩)
    simpa only [hstat tau htau] using h
  have hbound : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      ∃ B : ℝ, ∀ tau ∈ Icc a b, ∀ x : L.space.M, |v (tau, x)| ≤ B := by
    intro a b ha hab hb
    refine ⟨entropyKernelWindowBound (Module.finrank ℝ E) Y a, ?_⟩
    apply L.kernel_limit_abs_le_of_expanding_entropy J hflow K hK
      hRinf hwindow hN hphi ?_ ha hab hb
    intro tau htau x
    exact (hcompact {(tau, x)} (singleton_subset_iff.mpr ⟨htau, mem_univ x⟩)
      isCompact_singleton).tendsto_at (mem_singleton (tau, x))
  have hGaussian := eq_heatKernel_of_euclidean_isometry_secondMoment
    (v := fun tau x => v (tau, x))
    L.space.metric e hem hT (scaleKernelSecondMomentConstant_pos _).le L.space.basepoint
    hv.continuousOn hsp hheat (fun tau htau x => hv0 (tau, x) ⟨htau, mem_univ x⟩)
    hm hbound hmoment
  have heqGaussian : EqOn v (fun z : ℝ × L.space.M => heatKernel z.1 (e z.2))
      (Ioo 0 T ×ˢ univ) := by
    intro z hz
    simpa only [hebase, sub_zero] using hGaussian z.1 hz.1 z.2
  exact ⟨e, hebase, hemetric, phi, hphi, hlocal.congr_right heqGaussian,
    fun Q hQ hc => (hcompact Q hQ hc).congr_right (heqGaussian.mono hQ)⟩

end RicciFlow.Bamler.Regularity
