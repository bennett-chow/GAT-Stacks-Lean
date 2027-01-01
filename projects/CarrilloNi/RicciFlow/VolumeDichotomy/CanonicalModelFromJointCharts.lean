/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalModelFromCharts
import RicciFlow.VolumeDichotomy.JointClosedSpatialJets

/-! # Sufficient joint spacetime chart convergence for the canonical witness

Source smoothness is row-local through closed endpoints. Convergence is
required only on the retained closed slab, without any common future window.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle
variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{v, uE, uH} (I := I)} {σ : ℕ → ℕ}

/-- Raw finite-chart joint convergence of the actual comparison coefficients.
Each row is smooth near retained points once the chart is in its domain. -/
structure PointedJointJetAtlas (Φ : PointedCGHMaps X P σ)
    (gInf : ℝ → SmoothRiemannianMetric I P.M) (J : Set ℝ) (C : Set P.M) where
  size : ℕ
  center : Fin size → P.M
  coordOpen : Fin size → Set E
  coordCompact : Fin size → Set E
  isOpen : ∀ a, IsOpen (coordOpen a)
  target : ∀ a, coordOpen a ⊆ (extChartAt I (center a)).target
  isCompact : ∀ a, IsCompact (coordCompact a)
  compact_subset : ∀ a, coordCompact a ⊆ coordOpen a
  covers : C ⊆ ⋃ a, (extChartAt I (center a)).symm '' coordCompact a
  source_smooth : ∀ a, ∃ N : ℕ, ∀ n ≥ N, ∀ i j z, z ∈ J ×ˢ coordOpen a →
    ContDiffAt ℝ ∞ (fun w : ℝ × E => pointedComparisonGram Φ n w.1 (center a) i j w.2) z
  joint_convergence : ∀ a i j, MapCInfConvergenceOnCompacts (J ×ˢ coordOpen a)
    (fun n (w : ℝ × E) => pointedComparisonGram Φ n w.1 (center a) i j w.2)
    (fun w : ℝ × E => chartGramOnE (gInf w.1) (center a) i j w.2)

/-- Closed joint convergence gives the exact raw ordinary spatial atlas used
by the intrinsic witness constructor, after ignoring finitely many rows. -/
def PointedJointJetAtlas.toSpatial
    {Φ : PointedCGHMaps X P σ} {gInf : ℝ → SmoothRiemannianMetric I P.M}
    {J : Set ℝ} {C : Set P.M} (A : PointedJointJetAtlas Φ gInf J C) (hJ : IsCompact J)
    (hmodel : ∀ a i j z, z ∈ J ×ˢ A.coordOpen a →
      ContDiffAt ℝ ∞ (fun w : ℝ × E => chartGramOnE (gInf w.1) (A.center a) i j w.2) z) :
    PointedSpatialJetAtlas Φ gInf J C where
  size := A.size
  center := A.center
  coordOpen := A.coordOpen
  coordCompact := A.coordCompact
  isOpen := A.isOpen
  target := A.target
  isCompact := A.isCompact
  compact_subset := A.compact_subset
  covers := A.covers
  gram_convergence := by
    intro a i j K hK hKW r ε hε
    obtain ⟨N₀, hN₀⟩ := A.source_smooth a
    have hτ : Tendsto (fun n : ℕ => n + N₀) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ n + N₀; omega) tendsto_id
    obtain ⟨N₁, hN₁⟩ := uniform_spatial_iteratedFDeriv_of_closed_joint_mapCInf hJ
      (fun n z hz => hN₀ (n + N₀) (by omega) i j z hz) (hmodel a i j)
      ((A.joint_convergence a i j).comp_tendsto_atTop hτ) hK hKW r ε hε
    refine ⟨N₁ + N₀, fun n hn t ht y hy => ?_⟩
    have h₀ : N₀ ≤ n := by omega
    have he := hN₁ (n - N₀) (by omega) t ht y hy
    simpa only [Nat.sub_add_cancel h₀] using he

section Canonical
variable {M : Type v} {N : Type u}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
/-- The canonical model is genuinely jointly smooth at every retained
coefficient point strictly before time one. -/
theorem canonicalMetricFamily_chartGram_contDiffAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (p : M)
    (i j : Fin (Module.finrank ℝ E)) {z : ℝ × E} (ht : z.1 < 1)
    (hy : z.2 ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ContDiffAt ℝ ∞ (fun w : ℝ × E =>
      chartGramOnE (canonicalMetricFamily g f 1 hn.1 hn.2.1 w.1) p i j w.2) z := by
  let D := RealTimeInterval.ancient 1
  have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
    intro t ht
    have ht' : t < 1 := by simpa only [D, RealTimeInterval.ancient_carrier, mem_Iio] using ht
    change 0 < 1 - 1 * t
    linarith
  have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1 D hD
  have hreg : Iio (1 : ℝ) ⊆ D.regular := by
    simpa only [D, RealTimeInterval.ancient_regular] using
      (Subset.rfl : Iio (1 : ℝ) ⊆ Iio 1)
  have hg := hS.smoothMetric.chartGramOnE_contDiffOn hreg p i j
  have hyi : z.2 ∈ interior (extChartAt 𝓘(ℝ, E) p).target := by
    simpa only [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).interior_eq] using hy
  exact (hg z ⟨ht, hyi⟩).contDiffAt
    ((isOpen_Iio.prod isOpen_interior).mem_nhds ⟨ht, hyi⟩)

/-- Direct sufficient constructor from joint spacetime convergence of actual
comparison coefficients. Source smoothness is row-local at closed endpoints;
model regularity and all intrinsic convergence fields are proved internally. -/
def candidateCanonicalLimitWitnessOfJointAtlases
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (o : M)
    (B : ClosedBlowupSource (E := E) (N := N)) (tails : ∀ n : ℕ, BlowupSlabTail B n)
    (commonMaps : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞))
    (maps : ∀ n : ℕ, PointedCGHMaps (tails n).pointedSeq
      ((pointedCanonicalSlab g f hn o n).atTime 0) id)
    (common : ∀ n k, (maps n).partialDiffeomorph k = commonMaps ((tails n).offset + k))
    (hatlas : ∀ n, ∀ C : Set M, IsCompact C → ∀ a b : ℝ,
      Icc a b ⊆ (classicalSlab n).carrier →
      Nonempty (PointedJointJetAtlas (maps n)
        (pointedCanonicalSlab g f hn o n).S.family.metric (Icc a b) C)) :
    CandidateCanonicalLimitWitness (N := N) g f hn o := by
  apply candidateCanonicalLimitWitnessOfSpatialAtlases g f hn o B tails commonMaps maps common
  intro n C hC a b hab
  obtain ⟨A⟩ := hatlas n C hC a b hab
  refine ⟨A.toSpatial isCompact_Icc ?_⟩
  intro c i j z hz
  apply canonicalMetricFamily_chartGram_contDiffAt g f hn (A.center c) i j
    (hy := A.target c hz.2)
  have ht₀ : z.1 ≤ 0 := (hab hz.1).2
  linarith

end Canonical
end RicciFlow.VolumeDichotomy
