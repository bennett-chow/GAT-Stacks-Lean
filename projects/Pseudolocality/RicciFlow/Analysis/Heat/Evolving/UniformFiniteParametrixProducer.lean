/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.UniformCapParametrixRemainder
import RicciFlow.Analysis.Heat.Evolving.CompactFiniteRemainder
import RicciFlow.Analysis.Heat.Evolving.CoreSignedPoleTransport
import RicciFlow.Analysis.Heat.Evolving.CoreResidualTransport
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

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
  [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual shared finite parametrix has one prototype constant chosen
before any agreeing cap metric, its kernel, support collar, pole or time. It
supplies the original residual and signed delta laws, the prototype remainder,
and the same numerical remainder on every agreeing closed cap. -/
theorem actual_finite_parametrix_with_uniform_cap_remainder
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J₁ : Set ℝ} (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J₁)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (n : ℕ) (hn : (Module.finrank ℝ E : ℝ) / 2 < n) :
    let P := atlasParametrix basis g J₀ J₁ d n
    ∃ A ≥ 0, SignedApproximateIdentity g P a b ∧ ResidualBound g P a b n A (b - a) ∧
      (∀ K : KernelFunction M, IsEvolvingHeatKernel g a b K →
        FiniteRemainderLaw g K P a b n A (b - a)) ∧
      ∀ (G : ℝ → SmoothRiemannianMetric J N), MetricFamilyLocallySmoothOn G a b →
      ∀ (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
        (Φ : Diffeomorph I J U V ∞),
      (∀ r ∈ Icc a b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
        (g r).restrictOpen U) →
      ∀ (y : U) (Q : Set M), IsCompact Q → Q ⊆ U →
      ∀ (K : KernelFunction N), IsEvolvingHeatKernel G a b K →
      ∀ s ∈ Ico a b,
      (∀ r ∈ Icc a b, ∀ x ∉ Q,
        normalParametrix g d.coefficients d.domain d.radius n s (r, y.val, x) = 0) →
      let q := fun r => (Subtype.val : V → N).extend
        (fun z : V => P (Φ.symm z).val r y.val s) 0
      (∀ r ∈ Ioc s b, ∀ z,
        |fixedPoleResidual G q s b z r| ≤
          A * (r - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2)) ∧
      (∀ t ∈ Ioc s b, ∀ x : N,
        |K x t (Φ y).val s - q t x| ≤
          A / ((n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
            (t - s) ^ ((n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2)) := by
  intro P
  have hP := atlasParametrix_kernelSmoothOn basis g d n hKJ
  have hδ := atlasParametrix_signedApproximateIdentity basis g d n hKJ
  obtain ⟨A, hA, hres⟩ := atlasParametrix_residualBound basis g d n hab.le hKJ hg
  have hR := hres (b - a)
  refine ⟨A, hA, hδ, hR, ?_, ?_⟩
  · intro K hK
    exact finiteRemainderLaw_of_residualBound hg hK hP hδ (by linarith) hR
  · intro G hG U V Φ hmetric y Q hQ hQU K hK s hs hz
    have hh := finite_parametrix_remainder_on_agreeing_cap basis g G d hab hKJ hg
      U V Φ hmetric y hQ hQU n hn hA hR hG K hK hs hz
    exact ⟨hh.1, fun t ht x => (hh.2 t ht x).2.2⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
