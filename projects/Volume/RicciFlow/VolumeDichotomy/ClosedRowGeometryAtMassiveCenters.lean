/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RetainedSourceChartCapturesMassiveBalls
import RicciFlow.VolumeDichotomy.RetainedChartRicciPinching
import RicciFlow.VolumeDichotomy.InnerClosedRowMovingBallVolume

/-! # Joint curvature and volume tests for the actual row at every heat-mass center -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

/-- On a prescribed exhausting sequence of closed rows, the same late indices
give both tests at every center satisfying the mass threshold. A source mass core
and source ball lower bound are enough. The center and radius may vary with the row. -/
theorem eventually_closed_ricci_and_volume_at_every_massive_center
    (g : SmoothRiemannianMetric (𝓡 4) D) (p : D)
    (compact : ∀ a, IsCompact (riemannianClosedBallOf g p a))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (μ : ℕ → Measure N)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i)) (m : Set D → ℝ)
    {η A : ℝ} (hA : 0 < A) (mass : 1 - η < m (riemannianClosedBallOf g p A))
    (σ : ℕ → ℕ) (exhaust : ∀ K : Set D, IsCompact K →
      ∃ c : RegularSliceComparison g p G μ m, K ⊆ c.domain ∧ ∃ o, c.seq = fun i => σ (i+o))
    {r L c ε κ : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hc : 0 < c) (hε : 0 < ε)
    (ric : ∀ x, ∀ v : TangentSpace (𝓡 4) x, 0 ≤ ricciTensor g x v v)
    (vol : ∀ y ∈ riemannianClosedBallOf g p (8 * (A+r+L+1)), ∀ t, 0 < t → t ≤ c →
      ENNReal.ofReal (κ * t^4) ≤ riemannianVolumeMeasure (𝓡 4) D g (riemannianBallOf g y t)) :
    ∀ᶠ i in atTop, ∀ z : N, η ≤ (μ (σ i)).real (riemannianClosedBallOf (G (σ i)) z r) →
      (∀ q ∈ riemannianClosedBallOf (G (σ i)) z L, ∀ v : TangentSpace 𝓘(ℝ, E) q,
        -ε * (G (σ i)).inner q v v ≤ ricciTensor (G (σ i)) q v v) ∧
      ∀ t, 0 < t → t ≤ c → ENNReal.ofReal (κ * t^4) ≤
        4 * riemannianVolumeMeasure 𝓘(ℝ, E) N (G (σ i)) (riemannianBallOf (G (σ i)) z (3*t)) := by
  let B := 8*(A+r+L+1)
  obtain ⟨F,C,hC,core,buffer,⟨o,rows⟩,capture⟩ :=
    exists_buffered_chart_capturing_massive_neighborhoods g p compact G μ prob m hA mass σ
      exhaust r L (2*c) hr hL (by positivity)
  let V := riemannianClosedBallOf g p (B+2*c)
  let K := (Subtype.val : F.domain → D) ⁻¹' V
  have cK : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (compact _) (fun y hy => ⟨⟨y,buffer hy⟩,rfl⟩)
  have metric := F.eventually_closed_row_ricci_lower_on_image C hC (fun x _ => ric x.val) hε
  obtain ⟨n,tail⟩ := eventually_atTop.mp
    (capture.and (metric.and (F.eventually_source_ball_volume_le_closed_row_ball K cK)))
  filter_upwards [eventually_ge_atTop (n + o)] with j hj
  let i := j-o
  have hi : n ≤ i := by dsimp [i]; omega
  have shift : i + o = j := by dsimp [i]; omega
  have ind : F.seq i = σ j := by rw [rows]; exact congrArg σ shift
  rw [← ind]
  intro z heavy
  have cover := (tail i hi).1 z heavy
  refine ⟨fun q hq => (tail i hi).2.1 q (cover hq), ?_⟩
  intro t ht small
  have self : z ∈ riemannianClosedBallOf (G (F.seq i)) z L := by
    change riemannianEDistOf _ z z ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨y,hy,eq⟩ := cover self
  rw [core] at hy
  have hyB : y.val ∈ riemannianClosedBallOf g p B := hy
  have inner : riemannianClosedBallOf g y.val (2*t) ⊆ Subtype.val '' K := by
    intro x hx
    have inside : x ∈ V := by
      change riemannianEDistOf g p x ≤ ENNReal.ofReal (B + 2*c)
      have posB : 0 ≤ B := by dsimp [B]; positivity
      rw [ENNReal.ofReal_add posB (by positivity : 0 ≤ 2*c)]
      exact (riemannianEDistOf_triangle g p y.val x).trans
        (add_le_add hyB (hx.trans (ENNReal.ofReal_le_ofReal (by linarith))))
    exact ⟨⟨x,buffer inside⟩,inside,rfl⟩
  have onrow := (tail i hi).2.2 y t ht inner
  rw [eq] at onrow
  exact (vol y.val hyB t ht small).trans onrow

end RicciFlow.VolumeDichotomy
