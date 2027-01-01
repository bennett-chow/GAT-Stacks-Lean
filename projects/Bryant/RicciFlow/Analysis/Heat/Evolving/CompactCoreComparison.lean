/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactCoreResidual
import RicciFlow.Analysis.Heat.Evolving.CompactFiniteRemainder

/-! # A uniform finite-parametrix comparison with the actual complete kernel -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory Filter HeatParametrix
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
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

/-- One atlas constant controls comparison with the same actual conservative
kernel, uniformly for all earlier poles in the prescribed compact core. No
finite-volume hypothesis or extra property of the cap kernel is used. -/
theorem compact_core_parametrix_uniform_comparison
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {J₀ J₁ : Set ℝ} (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J₁)
    (hg : MetricFamilyLocallySmoothOn g a b) (hG : MetricFamilyLocallySmoothOn G a b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U) {Q C : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hz : ∀ y ∈ C, ∀ n : ℕ, ∀ s : ℝ, ∀ r ∈ Icc a b, ∀ x ∉ Q,
      normalParametrix g d.coefficients d.domain d.radius n s (r, y, x) = 0)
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
    (n : ℕ) (hn : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    let P := atlasParametrix basis g J₀ J₁ d n
    ∃ A ≥ 0, ∀ y : U, y.val ∈ C → ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x : N,
      let q := fun r => (Subtype.val : V → N).extend
        (fun z : V => P (Φ.symm z).val r y.val s) 0
      |K x t (Φ y).val s - q t x| ≤
        A / ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1) *
          (t - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1) := by
  classical
  intro P
  obtain ⟨A, hA, hR⟩ := compact_core_parametrix_uniform_residual basis g G d hab.le hKJ
    hg U V Φ hmetric hQ hQU hz n
  refine ⟨A, hA, ?_⟩
  intro y hy s t has hst htb x q
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  obtain ⟨L, hL, _, hzero, hqsm, hi, ⟨B, hB, hBmass⟩, hweak, _⟩ :=
    compact_core_parametrix_properties basis g G d hab hKJ hg U V Φ hmetric y hQ hQU
      (hz y.val hy) n hs
  have hbound := compact_fixedPole_finite_remainder x (Φ y).val hG hK hqsm hL hzero
    has hst htb
    (fun r hr z => hadjoint ((t, x), (r, z)) ⟨has.trans hr.1.le, hr.2, htb⟩)
    (fun r hr => hmass r t (has.trans hr.1.le) hr.2 htb x)
    (hweakK t (has.trans_lt hst) htb x) hB
    (by
      filter_upwards [hBmass, self_mem_nhdsWithin] with r hr hrS
      exact ⟨hi r hrS, hr⟩)
    (fun f hf _ => hweak f hf) hn
    (fun r hr z => hR y hy s hs r ⟨hr.1, hr.2.le.trans htb⟩ z)
  exact hbound.2.2.2

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
