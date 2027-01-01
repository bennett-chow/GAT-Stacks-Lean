/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PengLuKernelConsumer

/-! # Subprobability of chosen minimal rows before stochasticity -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

section Minimal
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Minimality gives an upper mass bound from any subprobability fundamental
competitor. Probability of the chosen rows is not a premise. -/
theorem IsMinimalConjugateDensity.measure_univ_le_one_of_subprobability
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {ν : ℝ → Measure M} {k k' : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity G l h p ν k)
    (H' : IsConjugateFundamentalDensity G l h p k')
    (hm : ∀ s ∈ Ioo l h, ∫⁻ x, ENNReal.ofReal (k' s x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s) ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo l h) : ν s univ ≤ 1 := by
  calc
    ν s univ = ∫⁻ x, ENNReal.ofReal (k s x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s) := by
      rw [← H.represents s hs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ ≤ ∫⁻ x, ENNReal.ofReal (k' s x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (H.minimal k' H' s hs x)
    _ ≤ 1 := hm s hs
end Minimal

section Witness
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace CandidateCanonicalLimitWitness

/-- The actual closed-source compactness theorem supplies a subprobability
competitor for each specified minimal rescaled row, without a Markov input. -/
theorem transportedPoleMeasure_mass_le_one
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (hmin : HasMinimalRescaledPoleKernels hn μ)
    (n : ℕ) {q h : ℝ} (hq : 0 < q) (hh : h ≤ q / 2) (hh0 : 0 < h) (p : M) :
    ∀ s ∈ Ioo (-((n : ℝ)+1)) h, (transportedPoleMeasure hn μ q h p s) univ ≤ 1 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let l := -((n : ℝ)+1)
  let d := 2 * scalarSourceDepth n q + 1
  let V := scalarDiagonalTail W.source n q
  let Φ := W.scalarComparisonMap d V
  let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) hq hh
  have hl : l < h := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhq : h < q := hh.trans_lt (half_lt_self hq)
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hsol := scalarBlowupMetric_isSolutionOn hn hq D (fun _ ht => ht)
  have hreg : Icc l h ⊆ D.regular := fun _ hs => hs.2.trans_lt hhq
  obtain ⟨_, _, k', hfund, hmass, _⟩ := pengLu_conjugate_kernel_compactness E M N
    l h hl (localSignScaledMetric hn q hq)
    (fun j => V.scalarRecanonicalMetric ((W.tail d).offset+j) hq) Φ K
    (nativeRicciFlowOn_of_solutionOn_regular_subset _ hsol hreg)
    (fun j => V.scalarRecanonicalRicciFlowOn (n := n) ((W.tail d).offset+j) hq hh le_rfl)
    (fun j s hs => V.scalarDiagonalKernel_spec _ hq hh s ⟨hs.1.le, hs.2.le⟩ h
      ⟨hl.le, le_rfl⟩ hs.2.le)
    ⟨W.scalarKernelComparison n hq hh V⟩ p id strictMono_id
  obtain ⟨k, hk⟩ := hmin q l h hq hl hhq p
  exact fun s hs => hk.measure_univ_le_one_of_subprobability hfund hmass hs

/-- Every strict-past chosen row on the original model has mass at most one.
Fixed normalization q=2, h=1 makes its old time exactly s−1. -/
theorem minimal_past_measure_mass_le_one
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (hmin : HasMinimalRescaledPoleKernels hn μ)
    (x : M) {t : ℝ} (ht : t < 0) : μ x t univ ≤ 1 := by
  let φ := canonicalPoleDiffeomorph hn (1/2)
  let p := φ.symm x
  let s := t+1
  obtain ⟨n, hdepth⟩ := exists_nat_gt (-s)
  have hs : s ∈ Ioo (-((n : ℝ)+1)) 1 := by
    constructor
    · linarith only [hdepth]
    · dsimp [s]; linarith only [ht]
  have hm := W.transportedPoleMeasure_mass_le_one μ hmin n
    (q := 2) (h := 1) (by norm_num) (by norm_num) (by norm_num) p s hs
  change ((μ (φ p) ((s-1)/(2-1))).map φ.symm) univ ≤ 1 at hm
  rw [Measure.map_apply φ.symm.continuous.measurable MeasurableSet.univ] at hm
  have htime : (s-1)/(2-1) = t := by dsimp [s]; norm_num
  rw [htime] at hm
  simpa [p] using hm

end CandidateCanonicalLimitWitness
end Witness
end RicciFlow.VolumeDichotomy
