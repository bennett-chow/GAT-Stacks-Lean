/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

import RicciFlow.Analysis.Heat.Evolving.FixedCoreParametrix

/-! # The actual finite parametrix transported from a fixed closed core -/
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

/-- Every finite order of a localized actual atlas yields one compact signed
candidate on the target manifold, with actual weak pole, absolute mass and
residual estimates. The target manifold need not be compact. -/
theorem compact_core_parametrix_properties
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {J₀ J₁ : Set ℝ} (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J₁)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U)
    (y : U) {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hz : ∀ n : ℕ, ∀ s : ℝ, ∀ r ∈ Icc a b, ∀ x ∉ Q,
      normalParametrix g d.coefficients d.domain d.radius n s (r, y.val, x) = 0)
    (n : ℕ) {s : ℝ} (hs : s ∈ Ico a b) :
    let P := atlasParametrix basis g J₀ J₁ d n
    let q := fun r => (Subtype.val : V → N).extend
      (fun z : V => P (Φ.symm z).val r y.val s) 0
    ∃ L : Set N, IsCompact L ∧ L ⊆ V ∧
      (∀ r ∈ Ioc s b, ∀ z ∉ L, q r z = 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry q) (Ioc s b ×ˢ univ) ∧
      (∀ r ∈ Ioc s b, Integrable (q r) (riemannianVolumeMeasure J N (G r))) ∧
      (∃ B ≥ 0, ∀ᶠ r in 𝓝[Ioc s b] s,
        (∫ z, |q r z| ∂riemannianVolumeMeasure J N (G r)) ≤ B) ∧
      (∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ φ →
        Tendsto (fun r => ∫ z, q r z * φ z ∂riemannianVolumeMeasure J N (G r))
          (𝓝[Ioc s b] s) (𝓝 (φ (Φ y).val))) ∧
      (∃ A ≥ 0, ∀ r ∈ Ioc s b, ∀ z,
        |fixedPoleResidual G q s b z r| ≤
          A * (r - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2)) := by
  exact compact_core_fixed_parametrix_properties basis g G d hab hKJ hg U V Φ hmetric
    y hQ hQU n hs (hz n s)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
