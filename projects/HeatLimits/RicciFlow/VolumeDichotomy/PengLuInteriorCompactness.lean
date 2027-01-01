/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.BackwardEuclideanCoefficients
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateDensity
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Congruence
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Interior inputs for Peng Lu's conjugate-kernel compactness theorem -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The frozen Ricci-flow predicate on a nondegenerate closed interval supplies
the analytic solution interface with exactly the same time-dependent metric. -/
theorem isSolutionOn_closed_of_isRicciFlowOn
    {l h : ℝ} (hl : l < h) {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    (hg : IsRicciFlowOn g (Icc l h)) :
    IsSolutionOn ({ base.metric := g } : SolutionOn (RealTimeInterval.closed l h hl.le)) := by
  let D := RealTimeInterval.closed l h hl.le
  change IsSolutionOn ({ base.metric := g } : SolutionOn D)
  apply isSolutionOn_of_joint_metric D (uniqueDiffOn_Icc hl) g
    ((hg.locallySmooth l (left_mem_Icc.2 hl.le) h (right_mem_Icc.2 hl.le) hl.le).contMDiffOn)
  exact fun t ht => hg.equation t (D.regular_subset ht)

/-- The fixed-terminal kernel on a closed Ricci flow is a smooth, positive conjugate
solution with unit mass at each interior time. The equation uses the scalar
curvature of the original row. -/
theorem actual_closed_kernel_interior [CompactSpace N]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {K : KernelFunction N} {l h : ℝ}
    (hg : IsRicciFlowOn g (Icc l h))
    (hK : ∀ a ∈ Ioo l h, IsEvolvingHeatKernel g a h K) (p : N) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × N => K p h z.2 z.1) (Ioo l h ×ˢ univ) ∧
    (∀ s ∈ Ioo l h, ∀ x,
      HasDerivAt (fun t => K p h x t)
        (-laplacian (LeviCivita (g s)) (g s) (fun y => K p h y s) x +
          metricScalarAt (g s) x * K p h x s) s) ∧
    (∀ s ∈ Ioo l h, ∀ x, 0 < K p h x s) ∧
    ∀ s ∈ Ioo l h,
      ∫⁻ y, ENNReal.ofReal (K p h y s) ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (g s) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have ha : (l + z.1) / 2 ∈ Ioo l h := ⟨by linarith [hz.1.1], by linarith [hz.1.1, hz.1.2]⟩
    have hnhds : Ico ((l + z.1) / 2) h ×ˢ (univ : Set N) ∈ 𝓝 z :=
      prod_mem_nhds (Ico_mem_nhds (by linarith [hz.1.1]) hz.1.2) univ_mem
    exact (((hK _ ha).smooth.contMDiff_earlier le_rfl p).contMDiffAt hnhds).contMDiffWithinAt
  · intro s hs x
    have ha : (l + s) / 2 ∈ Ioo l h := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
    have hd := (hK _ ha).adjoint_hasDerivAt ⟨by linarith [hs.1], hs.2⟩ le_rfl p x
    have ht : s ∈ interior (Icc l h) := mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds hs.1 hs.2)
    rw [hg.traceTimeDerivMetric_eq ht x] at hd
    convert hd using 1
    ring
  · intro s hs x
    exact (hK s hs).positive s h le_rfl hs.2 le_rfl p x
  · intro s hs
    have hi := (hK s hs).integrableEarlier s h le_rfl hs.2 le_rfl p (fun _ => 1) continuous_const
    have hi' : Integrable (fun y => K p h y s) (sliceVolume g s) := by simpa using hi
    change ∫⁻ y, ENNReal.ofReal (K p h y s) ∂sliceVolume g s = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hi'
      (Eventually.of_forall fun y => ((hK s hs).positive s h le_rfl hs.2 le_rfl p y).le),
      (hK s hs).mass s h le_rfl hs.2 le_rfl p, ENNReal.ofReal_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pulling back a fixed-terminal kernel by a time-independent injective local
diffeomorphism preserves its interior equation and gives a local mass bound. -/
theorem actual_closed_kernel_pullback_interior [SigmaCompactSpace M] [CompactSpace N]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {K : KernelFunction N} {l h : ℝ}
    (hg : IsRicciFlowOn g (Icc l h))
    (hK : ∀ a ∈ Ioo l h, IsEvolvingHeatKernel g a h K) (p : N)
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hinj : Function.Injective f) :
    let m := fun s => localPullMetric (g s) f hf
    let u := fun s x => K p h (f x) s
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo l h ×ˢ univ) ∧
    (∀ s ∈ Ioo l h, ∀ x, HasDerivAt (fun t => u t x)
      (-laplacian (LeviCivita (m s)) (m s) (u s) x + metricScalarAt (m s) x * u s x) s) ∧
    (∀ s ∈ Ioo l h, ∀ x, 0 < u s x) ∧
    ∀ s ∈ Ioo l h,
      ∫⁻ x, ENNReal.ofReal (u s x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (m s) ≤ 1 := by
  dsimp only
  obtain ⟨hu, hPDE, hpos, hmass⟩ := actual_closed_kernel_interior hg hK p
  refine ⟨?_, ?_, fun s hs x => hpos s hs (f x), ?_⟩
  · exact hu.comp ((contMDiff_fst.prodMk (hf.contMDiff.comp contMDiff_snd)).contMDiffOn)
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  · intro s hs x
    have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => K p h y s) univ :=
      hu.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        (fun y _ => ⟨hs, mem_univ y⟩)
    have hlap := laplacian_localPull_of_contMDiffOn (g s) f hf isOpen_univ hslice x (mem_univ _)
    rw [show (fun y => K p h (f y) s) = (fun y => K p h y s) ∘ f by rfl, hlap,
      metricScalarAt_localPull]
    exact hPDE s hs (f x)
  · intro s hs
    have hm := setLIntegral_image_of_injective_local_isometry (localPullMetric (g s) f hf) (g s)
      f hf hinj (localPullMetric_inner (g s) f hf) univ (fun y => ENNReal.ofReal (K p h y s))
    rw [Measure.restrict_univ] at hm
    rw [← hm, ← hmass s hs]
    exact setLIntegral_le_lintegral _ _

omit [T2Space N] in
/-- On a fixed relatively compact open set, the prescribed maps are eventually
defined everywhere on its closure and the prescribed pole. -/
theorem InnerKernelComparison.restrictOpen_tail
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (H : InnerKernelComparison l h G g Φ) (U : Opens M)
    (hU : IsCompact (closure (U : Set M))) (p : M) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, p ∈ (Φ (σ j)).source ∧ closure (U : Set M) ⊆ (Φ (σ j)).source ∧
      ∀ s ∈ Icc l h, ∀ x : U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
        ((H.extensionMetric (σ j) s).restrictOpen U).inner x v w = (g (σ j) s).inner (Φ (σ j) x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (σ j)) x.val v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (σ j)) x.val w) := by
  apply eventually_atTop.1
  filter_upwards [hσ.tendsto_atTop.eventually (H.agrees (insert p (closure (U : Set M)))
    (hU.insert p))] with j hj
  obtain ⟨V, -, hCV, hVsrc, hmetric⟩ := hj
  refine ⟨hVsrc (hCV (mem_insert p _)), fun x hx => hVsrc (hCV (mem_insert_of_mem p hx)), ?_⟩
  intro s hs x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  exact hmetric s hs x.val (hCV (mem_insert_of_mem p (subset_closure x.2))) v w

omit [T2Space N] in
/-- The intrinsic spatial estimates restrict to open submanifolds and pass to
every prescribed subsequence. -/
theorem InnerKernelComparison.restrictOpen_jets
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (H : InnerKernelComparison l h G g Φ) (U : Opens M) [SigmaCompactSpace U]
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (C : Set U) (hC : IsCompact C) (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc l h,
      metricDerivNormSupOn C m ((H.extensionMetric (σ j) s).restrictOpen U)
        ((G s).restrictOpen U) (H.reference.restrictOpen U) < η := by
  filter_upwards [hσ.tendsto_atTop.eventually
    (H.jets (Subtype.val '' C) (hC.image continuous_subtype_val) m η hη)] with j hj
  intro s hs
  rw [metricDerivNormSupOn_restrictOpen]
  exact hj s hs

/-- On any fixed relatively compact open set, a tail of the restricted extensions
are solutions of the Ricci flow equation. Their identification with the actual
closed pullbacks is needed only on the working time slab. -/
theorem InnerKernelComparison.eventually_isSolutionOn_restrictOpen [SigmaCompactSpace M]
    [SigmaCompactSpace N]
    {l h : ℝ} (hl : l < h) {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (H : InnerKernelComparison l h G g Φ) (U : Opens M) (hU : IsCompact (closure (U : Set M)))
    (hg : ∀ j, IsRicciFlowOn (g j) (Icc l h)) :
    ∀ᶠ j in atTop, IsSolutionOn
      ({ base.metric := fun s => (H.extensionMetric j s).restrictOpen U } :
        SolutionOn (RealTimeInterval.closed l h hl.le)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  let D := RealTimeInterval.closed l h hl.le
  filter_upwards [H.agrees (closure (U : Set M)) hU] with j hj
  obtain ⟨V, -, hV, hVsrc, heq⟩ := hj
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D := { base.metric := g j }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hl (hg j)
  obtain ⟨S', hS', hmetric⟩ := Perelman.KappaSolutions.exists_local_solution_of_partialDiffeomorph
    S hS (Φ j) U (subset_closure.trans (hV.trans hVsrc))
  apply hS'.congr_metric
  intro s hs
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  exact (hmetric s x v w).trans (heq s hs x.val (hV (subset_closure x.2)) v w).symm

/-- Spatial metric jets of Ricci flow solutions give the backward parabolic
coefficient hypotheses on a common open submanifold. The potential is the
negative scalar curvature of the same metric in elapsed time from `h`. -/
theorem parabolicCoefficientConvergence_of_ricci_flow_solutions
    {l h : ℝ} (hl : l < h) (U : Opens M) [SigmaCompactSpace U]
    (m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (m₀ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hm : ∀ n, IsSolutionOn
      ({ base.metric := m n } : SolutionOn (RealTimeInterval.closed l h hl.le)))
    (hm₀ : IsSolutionOn ({ base.metric := m₀ } : SolutionOn (RealTimeInterval.closed l h hl.le)))
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hconv : ∀ C : Set U, IsCompact C → ∀ d : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc l h, metricDerivNormSupOn C d (m n s) (m₀ s) R < η) :
    ParabolicCoefficientConvergence U (h - l)
      (fun n t => m n (h - t)) (fun t => m₀ (h - t))
      (fun n t x => -metricScalarAt (m n (h - t)) x)
      (fun t x => -metricScalarAt (m₀ (h - t)) x) := by
  let D := RealTimeInterval.closed l h hl.le
  let S (n : ℕ) : SolutionOn (I := 𝓘(ℝ, E)) (M := U) D := { base.metric := m n }
  let S₀ : SolutionOn (I := 𝓘(ℝ, E)) (M := U) D := { base.metric := m₀ }
  have hreg : Ioo l h ⊆ D.regular := subset_rfl
  have hwindow (c : ℝ) (hc : l ≤ c) : ∀ C : Set U, IsCompact C → ∀ d : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc c h,
        metricDerivNormSupOn C d ((S n).base.metric s) (S₀.base.metric s) R < η := by
    intro C hC d η hη
    obtain ⟨N, hN⟩ := hconv C hC d η hη
    exact ⟨N, fun n hn s hs => hN n hn s ⟨hc.trans hs.1, hs.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p a b ha hab hb
    have hca : l < h - b := by linarith
    have hch : h - b < h := by linarith
    have hJ : ∀ t ∈ Icc a b, h - t ∈ Icc (h - b) h :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨fun n => contDiffOn_backward_euclidean_coefficients (S n) (hm n)
        hca hch rfl hreg h p hJ,
      contDiffOn_backward_euclidean_coefficients S₀ hm₀ hca hch rfl hreg h p hJ⟩
  · intro p a b ha hab hb K hK hKt q d
    let c := (l + (h - b)) / 2
    have hlc : l < c := by dsimp [c]; linarith
    have hch : c < h := by dsimp [c]; linarith
    have hJ : Icc a b ⊆ Ioo (h - h) (h - c) := by
      intro t ht
      exact ⟨by linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
    exact tendstoUniformlyOn_mixed_backward_euclidean_coefficient_jets S hm S₀ hm₀
      hlc hch rfl hreg R (hwindow c hlc.le) h p (uniqueDiffOn_Icc hab) isCompact_Icc hJ hK hKt q d
  · intro p a b ha hab hb K hK hKt
    have hK' := hK.image (toEuclidean (E := E)).symm.continuous
    have hKt' : (toEuclidean (E := E)).symm '' K ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
      rintro w ⟨y, hy, rfl⟩
      exact hKt hy
    have hlc : l < h - b := by linarith
    have hch : h - b < h := by linarith
    obtain ⟨hsymm, ell, hell, he⟩ := exists_eventual_chart_ellipticity_closed_window
      S₀ hm₀ hlc hch subset_rfl hreg m R (hwindow (h - b) hlc.le) p hK' hKt'
    refine ⟨ell, hell, ?_⟩
    filter_upwards [he] with n hn
    intro t ht y hy
    have ht' : h - t ∈ Icc (h - b) h := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hy' : (toEuclidean (E := E)).symm y ∈ (toEuclidean (E := E)).symm '' K := ⟨y, hy, rfl⟩
    refine ⟨?_, fun z => ?_⟩
    · simpa only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space, chartInvGramOnE_def] using hsymm n (h - t) ht' _ hy'
    · simpa only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space, chartInvGramOnE_def] using hn (h - t) ht' _ hy' z

/-- The same intrinsic convergence also supplies a uniform positive lower bound
for the coordinate volume densities on each interior chart cylinder. -/
theorem exists_eventual_backward_chartDensity_lower_bound
    {l h : ℝ} (hl : l < h) (U : Opens M) [SigmaCompactSpace U]
    (m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (m₀ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hm₀ : IsSolutionOn ({ base.metric := m₀ } : SolutionOn (RealTimeInterval.closed l h hl.le)))
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hconv : ∀ C : Set U, IsCompact C → ∀ d : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc l h, metricDerivNormSupOn C d (m n s) (m₀ s) R < η)
    (p : U) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < h - l)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ K,
      δ ≤ chartDensityOnE (m n (h - t)) p ((toEuclidean (E := E)).symm y) := by
  let D := RealTimeInterval.closed l h hl.le
  let S₀ : SolutionOn (I := 𝓘(ℝ, E)) (M := U) D := { base.metric := m₀ }
  have hreg : Ioo l h ⊆ D.regular := subset_rfl
  have hlc : l < h - b := by linarith
  have hch : h - b < h := by linarith
  have hwindow : ∀ C : Set U, IsCompact C → ∀ d : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc (h - b) h,
        metricDerivNormSupOn C d (m n s) (S₀.base.metric s) R < η := by
    intro C hC d η hη
    obtain ⟨N, hN⟩ := hconv C hC d η hη
    exact ⟨N, fun n hn s hs => hN n hn s ⟨hlc.le.trans hs.1, hs.2⟩⟩
  have hK' := hK.image (toEuclidean (E := E)).symm.continuous
  have hKt' : (toEuclidean (E := E)).symm '' K ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    rintro w ⟨y, hy, rfl⟩
    exact hKt hy
  obtain ⟨δ, hδ, -, he⟩ := exists_eventual_chartDensity_lower_bound_closed_window
    S₀ hm₀ hlc hch subset_rfl hreg m R hwindow p hK' hKt'
  exact ⟨δ, hδ, he.mono fun n hn t ht y hy => hn (h - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ _ ⟨y, hy, rfl⟩⟩

end RicciFlow.VolumeDichotomy
