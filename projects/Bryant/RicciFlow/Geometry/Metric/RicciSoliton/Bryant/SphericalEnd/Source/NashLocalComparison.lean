/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu and Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactCoreResidual
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalRemainder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalRow

/-! # Fixed-pole finite-parametrix comparison on an incomplete chart -/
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

/-- For a single local adjoint row, the same compact parametrix and error
constant work simultaneously for all earlier poles in the retained core. -/
theorem compact_parametrix_bound_of_localAdjointRow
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
    (p : N) (v : ℝ → N → ℝ) (hv : BryantBlueprint.LocalAdjointRow G a b p v)
    (n : ℕ) (hn : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    let P := atlasParametrix basis g J₀ J₁ d n
    ∃ A ≥ 0, ∀ y : U, y.val ∈ C → ∀ s ∈ Ico a b,
      let q := fun r => (Subtype.val : V → N).extend
        (fun z : V => P (Φ.symm z).val r y.val s) 0
      |v s (Φ y).val - q b p| ≤
        A / ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1) *
          (b - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1) := by
  classical
  intro P
  obtain ⟨A,hA,hR⟩ := compact_core_parametrix_uniform_residual basis g G d hab.le hKJ
    hg U V Φ hmetric hQ hQU hz n
  refine ⟨A,hA,?_⟩
  intro y hy s hs q
  obtain ⟨L,hL,_,hzero,hqsm,hi,⟨B,hB,hBmass⟩,hweak,_⟩ :=
    compact_core_parametrix_properties basis g G d hab hKJ hg U V Φ hmetric y hQ hQU
      (hz y.val hy) n hs
  exact compact_fixedPole_subprobability_bound p (Φ y).val hG hv.smooth hqsm hL hzero
    hs.1 hs.2 le_rfl (fun r hr z =>
      (hv.adjoint r ⟨hs.1.trans_lt hr.1,hr.2⟩ z).hasDerivWithinAt)
    (fun r hr => hv.mass r ⟨hs.1.trans hr.1.le,hr.2⟩) hv.terminal hB
    (by
      filter_upwards [hBmass,self_mem_nhdsWithin] with r hr hrS
      exact ⟨hi r hrS,hr⟩)
    (fun f hf _ => hweak f hf) hn (fun r hr => hR y hy s hs r ⟨hr.1,hr.2.le⟩)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
