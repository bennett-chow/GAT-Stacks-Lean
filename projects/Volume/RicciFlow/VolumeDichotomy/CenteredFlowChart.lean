/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalMetricExtraction
import DifferentialGeometry.Geometry.Metric.Convergence.EventualPullback

/-! # A single smooth pointed spacetime chart on a fixed interval -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Chart embeddings are independent of time. All curvature and potential
comparisons can therefore use the same subsequence, basepoints, and maps. -/
structure CenteredSmoothFlowChart
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : ℕ → M)
    (a b : ℝ) (hab : a ≤ b) (innerRadius outerRadius : ℝ) where
  domain : PointedRiemannianManifold.{v, v, v} 𝓘(ℝ, E)
  seq : ℕ → ℕ
  seq_strict : StrictMono seq
  chartMap : ℕ → domain.M → M
  localDiffeo : ∀ n, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartMap n)
  injective : ∀ n, Function.Injective (chartMap n)
  center_eq : ∀ n, chartMap n domain.basepoint = x (seq n)
  captures : ∀ n, riemannianClosedBallOf (G (seq n) b) (x (seq n)) innerRadius ⊆
    range (chartMap n)
  contained : ∀ n y, chartMap n y ∈
    riemannianClosedBallOf (G (seq n) b) (x (seq n)) outerRadius
  flow : SolutionOn (I := 𝓘(ℝ, E)) (M := domain.M) (RealTimeInterval.closed a b hab)
  solution : IsSolutionOn flow
  terminal : flow.base.metric b = domain.metric
  convergence : ∀ K : Set domain.M, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K j
      (localPullMetric (G (seq n) t) (chartMap n) (localDiffeo n))
      (flow.base.metric t) domain.metric < ε

/-- Local Hamilton compactness with the actual partial diffeomorphisms
restricted to the returned common open neighborhood. -/
theorem exists_centeredSmoothFlowChart [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (hS : ∀ i, IsSolutionOn (S i)) (x : ℕ → M)
    {R r a κ K s t : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hra : r + a ≤ R / 4)
    (hκ : 0 < κ) (hK : 0 < K) (hac : a ^ 4 * K ^ 2 ≤ 1)
    (hst : s < t) (hslab : Icc s t ⊆ D.carrier) (hregular : Ioo s t ⊆ D.regular)
    (hcompact : ∀ᶠ i in atTop, IsCompact (riemannianClosedBallOf ((S i).base.metric t) (x i) R))
    (hcurv : ∀ᶠ i in atTop, ∀ v ∈ Icc s t,
      ∀ y ∈ riemannianClosedBallOf ((S i).base.metric t) (x i) R,
        curvDerivNormSq 0 ((S i).base.metric v) y ≤ K ^ 2)
    (hvol : ∀ᶠ i in atTop, ∀ y ∈ riemannianClosedBallOf ((S i).base.metric t) (x i) r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        Integral.Measure.riemannianVolumeMeasure 𝓘(ℝ, E) M ((S i).base.metric t)
          (riemannianBallOf ((S i).base.metric t) y a)) :
    Nonempty (CenteredSmoothFlowChart (fun i => (S i).base.metric) x
      ((s + t) / 2) t (by linarith) r (R/4)) := by
  let X : PointedRiemannianSeq 𝓘(ℝ, E) :=
    ⟨fun i => { M := M, basepoint := x i, metric := (S i).base.metric t }⟩
  obtain ⟨φ, hφ, Q, top, ch, hm, ht₂, hsc, gQ, V, q, Φ, G, _, hq, hsource, hbase,
      hcapture, himage, _, _, L, _, hmetric, _, ρ, hρ, g, hg, hflow, hconv⟩ :=
    exists_local_flow_limit_of_curvature_bound_and_volume_lower_bound X S hS
      (fun _ => inferInstanceAs (ConnectedSpace M)) hr ha hra hκ hK hac hst hslab hregular
      (fun _ => rfl) hcompact hcurv hvol
  let _ : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace E V
  let _ : SigmaCompactSpace V := sigmaCompactSpace_of_locallyCompact_secondCountable
  let P : PointedRiemannianManifold 𝓘(ℝ, E) :=
    { M := V
      basepoint := ⟨q, hq⟩
      metric := gQ.restrictOpen V }
  let ψ := fun (k : ℕ) (y : V) => Φ (ρ k) y
  have hψ (k : ℕ) : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ k) :=
    PartialDiffeomorph.isLocalDiffeomorph_restrict_open_of_eqOn (Φ (ρ k))
      (subset_closure.trans (hsource _)) (fun _ _ => rfl)
  refine ⟨{
    domain := P
    seq := φ ∘ ρ
    seq_strict := hφ.comp hρ
    chartMap := ψ
    localDiffeo := hψ
    injective := ?_
    center_eq := fun n => hbase (ρ n)
    captures := ?_
    contained := ?_
    flow := {base.metric := g}
    solution := hflow
    terminal := hg
    convergence := ?_ }⟩
  · intro n y z he
    exact Subtype.ext ((Φ (ρ n)).injOn (hsource _ (subset_closure y.property))
      (hsource _ (subset_closure z.property)) he)
  · intro n y hy
    obtain ⟨z, hz, he⟩ := hcapture (ρ n) hy
    exact ⟨⟨z, hz⟩, he⟩
  · intro n y
    exact himage (ρ n) ⟨y.1, subset_closure y.property, rfl⟩
  · have heq (n : ℕ) (v : ℝ) :
        localPullMetric ((S (φ (ρ n))).base.metric v) (ψ n) (hψ n) = (L (ρ n)).base.metric v := by
      apply metric_ext_inner
      intro y
      ext u w
      rw [localPullMetric_inner]
      simpa only [ψ, mfderiv_restrict_open] using! (hmetric (ρ n) v y u w).symm
    intro K hK' j ε hε
    obtain ⟨N, hN⟩ := hconv K hK' j ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    intro v hv
    exact (heq n v).symm ▸ hN n hn v hv

end RicciFlow.VolumeDichotomy
