/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityKernels
import RicciFlow.VolumeDichotomy.ClosedRegularityWeakSplitting
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow

/-! # Strong splitting on the original closed approximators from a compact spacetime test -/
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


open Function RicciFlow.Bamler.Structure
open scoped ENNReal

namespace CandidateCanonicalLimitWitness

/-- Peng Lu compactness and minimality identify the kernel on the very
charts through which the compact test is transferred. Proposition 12.1 gives
a genuine strong coordinate with zero conjugate mean on every late closed
row. The model error may be concentrated at individual times. -/
theorem stronglySplit_at_zero_of_compact_coordinate
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (n : ℕ) {q : ℝ} (hq : 0 < q)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one) (p : M)
    {η δ : ℝ} (hη : 0 < η) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ weakToStrongSplittingThreshold η)
    (v : ℝ → M → ℝ) {U : Set ℝ} (hU : IsOpen U) {C : Set M} (hC : IsCompact C)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (U ×ˢ univ))
    (hz : ∀ t ∈ U, ∀ x ∉ C, v t x = 0) :
    let : CompactSpace N := ⟨W.source.closed⟩
    let J := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
    let l := -((n : ℝ) + 1)
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    let G := fun j => V.scalarRecanonicalMetric ((W.tail d).offset + j) hq
    let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset + j) hq (half_pos hq).le
    J ⊆ Ioo l 0 → J ⊆ U → ∀ τ : ℝ, 0 < τ →
    (∫⁻ t in J, ENNReal.ofReal
      (∫ x, unitCoordinateError (localSignScaledMetric hn q hq) J v t x ∂μ p (t / q))) +
      ENNReal.ofReal τ * volume J ≤ ENNReal.ofReal δ →
    ∀ᶠ j in atTop, IsStronglySplit (G j) (K j) 0 η 1 (Φ j p) 1 := by
  intro inst J l d Φ G K hwin hJU τ hτ hbudget
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  have hl : l < 0 := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hord := splitting_time_order (T := (0:ℝ)) hδ.1 hδ.2 zero_lt_one
  have ha := hwin ⟨le_rfl,hord.1.le⟩
  have hrow (j : ℕ) := V.scalarRecanonicalRicciFlowOn (n := n) ((W.tail d).offset+j) hq
    (half_pos hq).le le_rfl
  have hkernel (j : ℕ) := V.scalarDiagonalKernel_spec ((W.tail d).offset+j) hq
    (half_pos hq).le l ⟨le_rfl,hl.le⟩ 0 ⟨hl.le,le_rfl⟩ hl.le
  have hK (j : ℕ) := V.scalarDiagonalKernel_spec ((W.tail d).offset+j) hq
    (half_pos hq).le (splittingStart 0 δ 1) ⟨ha.1.le,ha.2.le⟩ 0 ⟨hl.le,le_rfl⟩ ha.2.le
  obtain ⟨k,hk,hraw⟩ := W.scalar_inner_kernel_uniform_at_zero hLu μ hprob hmin n hq V p
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hG := scalarBlowupMetric_isSolutionOn hn hq D (fun _ ht => ht)
  have hreg : Icc l 0 ⊆ D.regular := fun _ ht => ht.2.trans_lt hq
  let cmp := W.scalarKernelComparison n hq (half_pos hq).le V
  have hw := cmp.weaklySplit_of_integrated_compact_coordinate
    W.source.dimension hδ _ G Φ K (nativeRicciFlowOn_of_solutionOn_regular_subset _ hG hreg) hK
    p _ (fun t => hprob p (t/q)) k hk hC v hU hv hz hwin hJU (hraw C hC _ _ hwin) τ hτ hbudget
  filter_upwards [hw] with j hj
  obtain ⟨w,hw⟩ := hj
  apply exists_strongSplittingMap_of_weak (hkernel j)
    ((hrow j).locallySmooth _ ⟨le_rfl,hl.le⟩ _ ⟨hl.le,le_rfl⟩ hl.le)
    ha.1.le le_rfl hη hδ.1 zero_lt_one hsmall _ hw
  intro t ht y ξ
  have ht' : t ∈ interior (Icc l 0) := by
    rw [interior_Icc]
    exact ⟨ha.1.trans ht.1,ht.2⟩
  exact ((hrow j).hasDerivAt ht' y ξ ξ).deriv.ge

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
