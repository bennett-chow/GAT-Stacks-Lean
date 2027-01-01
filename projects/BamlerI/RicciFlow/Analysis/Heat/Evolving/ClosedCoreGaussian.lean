/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreGaussianLimit
import RicciFlow.Analysis.Heat.Evolving.CoreGaussianCoordinates
import RicciFlow.Analysis.Heat.Evolving.CompactPrototypeAtlas
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # Original terminal Gaussian limit from one actual closed core -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory Filter HeatParametrix
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One actual closed core containing the pole suffices to prove the original
uniform terminal Gaussian limit for the same conservative complete kernel.
All prototype, residual, weak pole and exponential-transport facts are produced. -/
theorem normalized_density_limit_of_closed_core
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (hG : MetricFamilyLocallySmoothOn G a b)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (G t))
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U)
    {K : KernelFunction N} (hK : KernelSmoothOn (I := J) K a b)
    (hadjoint : ∀ q ∈ kernelDomain N a b,
      HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
        (-sliceLaplacian G q.2.1 (fun z => K q.1.2 q.1.1 z q.2.1) q.2.2 -
          volumeRateWithin G a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1) q.2.1)
    (hmass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      Integrable (fun z => K x t z s) (riemannianVolumeMeasure J N (G s)) ∧
      (∀ z, 0 ≤ K x t z s) ∧ (∫ z, K x t z s ∂riemannianVolumeMeasure J N (G s)) = 1)
    (hweakK : ∀ t, a < t → t ≤ b → ∀ x, ∀ f : N → ℝ,
      ContMDiff J 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Tendsto (fun r => ∫ z, K x t z r * f z ∂riemannianVolumeMeasure J N (G r))
        (𝓝[Ico a t] t) (𝓝 (f x)))
    {T : ℝ} (hT : T ∈ Ioc a b) (p : U) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn
      (fun τ (w : TangentSpace J (Φ p).val) => normalizedTerminalDensity (Module.finrank ℝ F)
        K (Φ p).val T τ (expMap (G T) (Φ p).val (Real.sqrt τ • w)))
      (fun w => Real.exp (-(G T).inner (Φ p).val w w / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {w | (G T).inner (Φ p).val w w ≤ R ^ 2} := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨C, hC, hpC, hCU⟩ := exists_compact_subset U.isOpen p.property
  let basis := stdOrthonormalBasis ℝ E
  obtain ⟨ε, hε, gext, hgext, heq, Q, hQ, _, hQU, d, hz⟩ :=
    HeatParametrix.exists_compact_prototype_atlas basis g hab.le hg U.isOpen hC hCU
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgloc : MetricFamilyLocallySmoothOn gext a b := by
    intro z hz
    have hz' : z ∈ Ioo (a - ε) (b + ε) ×ˢ univ :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hz',
      fun q => (gext q.1).inner q.2, hgext, fun _ _ _ => rfl⟩
  have hmetric' : ∀ r ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ = (gext r).restrictOpen U := by
    intro r hr
    rw [heq r hr]
    exact hmetric r hr
  let n := Module.finrank ℝ E
  have hn : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    have hpos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (NeZero.pos _)
    dsimp only [n]
    linarith
  obtain ⟨A, _, hcomp⟩ := compact_core_parametrix_uniform_comparison basis gext G d hab hKJ
    hgloc hG U V Φ hmetric' hQ hQU hz hK hadjoint hmass hweakK n hn
  have hlim := core_gaussian_limit_of_uniform_comparison basis gext d U V Φ p hT
    (hKJ ⟨hT.1.le, hT.2⟩) (mem_interior_iff_mem_nhds.mp hpC) hCU n hcomp hR
  exact core_normal_gaussian_to_original (gext T) (RiemannianMetricComplete.of_compact _)
    (G T) (hcomplete T ⟨hT.1.le, hT.2⟩) U V Φ p (hmetric' T ⟨hT.1.le, hT.2⟩) hR.le hlim

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
