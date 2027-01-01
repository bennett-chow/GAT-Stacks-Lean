/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Seeds
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Connected
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Compact

/-! Smooth compact convergence back to the original manifolds on punctured limit shells. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
local notation "E" => Coordinates 4
variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- One sequence of genuine smooth embeddings covers a fixed compact subset of the
punctured four-ball of the specified limit. On the same maps the metric converges in
C¹, the markings converge uniformly, and a neighborhood of the marked compact set
captures all original points at bounded base distance. -/
theorem exists_marked_C1_embeddings_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) (S : SmoothRadialRegion b)
    {K : Set (puncturedFourBall b)} (hK : IsCompact K) (hne : K.Nonempty) :
    letI := S.atlas
    letI := S.manifold
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      ∃ (σ : ℕ → ℕ) (e : ∀ i, PartialDiffeomorph (𝓡 4) (𝓡 4)
          (puncturedFourBall b) (M (σ i)) ∞) (d : ℝ), StrictMono σ ∧ 0 < d ∧
        (∀ i, K ⊆ (e i).source) ∧
        (∀ i, IsMetricApproximation S.metric (g (σ i)) (e i) (1 / ((i:ℝ)+1))) ∧
        HasC1PullbackConvergence S.metric (fun i => g (σ i)) (fun i => e i) K ∧
        TendstoUniformlyOn (fun i z => C.map (σ i) (e i z)) Subtype.val atTop K ∧
        (∀ i, ∀ z ∈ (e i).target, dist ((e i).symm z).val (C.map (σ i) z) < 2 / ((i:ℝ)+1)) ∧
        (∃ B : ℝ, ∀ i, ∀ z ∈ K, (riemannianEDistOf (g (σ i)) (e i z) (p (σ i))).toReal ≤ B) ∧
        ∀ D : ℝ, ∀ᶠ i in atTop, ∀ z, (riemannianEDistOf (g (σ i)) z (p (σ i))).toReal < D →
          C.map (σ i) z ∈ cthickening d (Subtype.val '' K) → z ∈ (e i).target := by
  let := S.atlas
  let := S.manifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  let : ConnectedSpace (radialUnitLink b) :=
    connected_radialUnitLink_of_fixed_window g hg p hδ hδ₀ hRic hv hvol hpin b C.toPointed
  let : ConnectedSpace (puncturedFourBall b) := S.connected_puncturedFourBall
  let : LocallyCompactSpace (puncturedFourBall b) :=
    (puncturedFourBall b).isOpen.locallyCompactSpace
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  have hη : Tendsto (fun i => 3 * δ i) atTop (𝓝 0) := by simpa using hδ₀.const_mul 3
  obtain ⟨τ,hτ,hτb⟩ := extraction_forall_of_eventually
    (fun _ : ℕ => hη.eventually_lt_const zero_lt_one)
  let W := C.reindex τ hτ
  have hseed := nonempty_movingChartSeed_of_fixed_window (fun i => g (τ i)) (fun i => hg (τ i))
    (fun i => p (τ i)) (fun i => hδ (τ i)) (hδ₀.comp hτ.tendsto_atTop) (fun i => hRic (τ i))
    hv (fun i => hvol (τ i)) (hpin.comp hτ.tendsto_atTop) b W
  obtain ⟨T,σ,R,hσ,H⟩ := exists_regularChartCover_of_moving_seeds S.metric S.localDistance
    (fun i => g (τ i)) (fun i => p (τ i)) (hη.comp hτ.tendsto_atTop) (fun i => hRic (τ i))
    b (hK.image continuous_subtype_val) W (fun y => hseed ⟨y.val, by
      obtain ⟨z,_,hz⟩ := y.property
      exact hz ▸ z.property⟩)
  obtain ⟨ψ,e,d,hψ,hd,hs,hm,hC1,hcomp,hall,hbound,hbuf⟩ := H.exists_marked_C1_embeddings
    (R := 1) (fun i y => (hRic _ y).trans (hτb (σ i)).le) (fun i => hg _) hK hne
  exact ⟨τ ∘ σ ∘ ψ,e,d,hτ.comp (hσ.comp hψ),hd,hs,hm,hC1,hcomp,hall,hbound,hbuf⟩

end DifferentialGeometry.FourManifold
