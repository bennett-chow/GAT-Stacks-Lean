/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit

/-! # Closed kernel convergence at the unit-rescaled time-zero pole -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At zero pole time the transported measure is exactly the given kernel
at the original shrinker time. -/
theorem transportedPoleMeasure_zero (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (q : ℝ) (p : M) (s : ℝ) :
    transportedPoleMeasure hn μ q 0 p s = μ p (s / q) := by
  let φ := canonicalPoleDiffeomorph hn 0
  have hφ (x : M) : φ x = x := by
    dsimp only [φ, canonicalPoleDiffeomorph]
    rw [canonicalFlowDiffeomorph_apply, canonicalFlowParameter_zero, canonicalFlowMap_zero]
    rfl
  have hi : (φ.symm : M → M) = id :=
    funext fun x => (hφ (φ.symm x)).symm.trans (φ.apply_symm_apply x)
  unfold transportedPoleMeasure
  simp only [zero_div, sub_zero]
  change (μ (φ p) (s / q)).map φ.symm = _
  rw [hφ, hi, Measure.map_id]

namespace CandidateCanonicalLimitWitness

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Any converging family of closed comparison charts at normalized pole
time zero has the original rescaled kernel as its limit. The identification
uses Peng Lu compactness, mass one, and minimality explicitly. -/
theorem kernel_uniform_at_zero_of_comparison [CompactSpace N] [NeZero (Module.finrank ℝ E)]
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) {q l : ℝ} (hq : 0 < q) (hl : l < 0)
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (hg : ∀ j, IsRicciFlowOn (G j) (Icc l 0))
    (hK : ∀ j s, s ∈ Ioo l 0 → IsEvolvingHeatKernel (G j) s 0 (K j))
    (cmp : InnerKernelComparison l 0 (localSignScaledMetric hn q hq) G Φ) (p : M) :
    ∃ k : ℝ → M → ℝ, IsMinimalConjugateDensity (localSignScaledMetric hn q hq) l 0 p
        (fun s => μ p (s/q)) k ∧
      ∀ C : Set M, IsCompact C → ∀ a b : ℝ, Icc a b ⊆ Ioo l 0 → ∀ η : ℝ, 0 < η →
        ∀ᶠ j in atTop, ∀ s ∈ Icc a b, ∀ y ∈ C, |K j (Φ j p) 0 (Φ j y) s - k s y| < η := by
  obtain ⟨k,hk⟩ := hmin q l 0 hq hl hq p
  have hμ : transportedPoleMeasure hn μ q 0 p = fun t => μ p (t/q) :=
    funext (transportedPoleMeasure_zero hn μ q p)
  rw [hμ] at hk
  refine ⟨k,hk,?_⟩
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hG := scalarBlowupMetric_isSolutionOn hn hq D (fun _ ht => ht)
  have hreg : Icc l 0 ⊆ D.regular := fun _ ht => ht.2.trans_lt hq
  intro C hC a b hab η hη
  exact raw_kernel_uniform_of_pengLu_minimal hLu l 0 hl _ G Φ K
    (nativeRicciFlowOn_of_solutionOn_regular_subset _ hG hreg) hg hK cmp p _
    (fun t => hprob p (t/q)) hk C hC a b hab η hη

/-- The original closed scalar comparison rows realize the zero-pole
comparison at every positive spatial rescaling. -/
theorem scalar_inner_kernel_uniform_at_zero
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (n : ℕ) {q : ℝ} (hq : 0 < q)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one) (p : M) :
    let l := -((n : ℝ)+1)
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) hq (half_pos hq).le
    ∃ k : ℝ → M → ℝ, IsMinimalConjugateDensity (localSignScaledMetric hn q hq) l 0 p
        (fun s => μ p (s/q)) k ∧
      ∀ C : Set M, IsCompact C → ∀ a b : ℝ, Icc a b ⊆ Ioo l 0 → ∀ η : ℝ, 0 < η →
        ∀ᶠ j in atTop, ∀ s ∈ Icc a b, ∀ y ∈ C, |K j (Φ j p) 0 (Φ j y) s - k s y| < η := by
  intro l d Φ K
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  have hl : l < 0 := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact kernel_uniform_at_zero_of_comparison hLu μ hprob hmin hq hl _ Φ K
    (fun j => V.scalarRecanonicalRicciFlowOn (n := n) ((W.tail d).offset+j) hq
      (half_pos hq).le le_rfl)
    (fun j s hs => V.scalarDiagonalKernel_spec _ hq (half_pos hq).le s ⟨hs.1.le,hs.2.le⟩
      0 ⟨hl.le,le_rfl⟩ hs.2.le)
    (W.scalarKernelComparison n hq (half_pos hq).le V) p

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
