/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSteadyCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedLevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupPhysicalEmbeddings

/-! # Uniform original curvature comparisons in the physical first-blowup marking -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

open Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow
attribute [local instance] PointedRiemannianManifold.topology

attribute [local instance] PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem eventually_uniform_of_hereditary_moving
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {K : Set Y} (hK : IsCompact K)
    (F : ℕ → Y → ℝ) (G : Y → ℝ)
    (h : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (p : ℕ → Y) (x : Y), x ∈ K →
      (∀ n, p n ∈ K) → Tendsto p atTop (𝓝 x) →
      Tendsto (fun n => F (κ n) (p n)-G (p n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |F n x-G x| < ε := by
  classical
  by_contra hb
  obtain ⟨κ, hκ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  simp only [not_forall, exists_prop, not_lt] at hbad
  choose p hp he using hbad
  obtain ⟨x, hx, σ, hσ, hs⟩ := hK.tendsto_subseq hp
  have hlim := (h (κ ∘ σ) (hκ.comp hσ) (p ∘ σ) x hx (fun n => hp _) hs).abs
  have hh := hlim.eventually_lt_const (show |(0:ℝ)| < ε by simpa)
  obtain ⟨n, hn⟩ := hh.exists
  exact (he (σ n)).not_gt hn

include H hB he in
/-- On every compact region and every buffered first-time window, the very same
original spatial labels from the pointed compactness diffeomorphisms approximate
all prescribed intrinsic curvature norms of the steady physical worldlines. -/
theorem firstBlowup_exists_uniform_curvature_marking
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (s : Ioc a b) (hs : (s : ℝ) < b) (hsa : a + 1 < (s : ℝ))
    (ht : ∀ n, (s : ℝ) ∈ D.2.2.terminalCorrespondence.commonTimes (some (ns n)) none)
    (htw : ConvergesWithinOnCompacts (fun o => B.nativePairs B.rescaled ν D.1 (o.map ns))
      (D.2.2.terminalCorrespondence.reindex (Option.map ns)) ({b} ∪ {(s : ℝ)}))
    (x₀ : M) (m : ∀ n, (ofConjugateHeatFlowSupport
      (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s) :
    let C := D.2.2.terminalCorrespondence
    let E := strictPastSliceEquiv hdom e hb q hW hT s hs
    let j (n : ℕ) := C.embedding (some (ns n)) ⟨s, (ht n).1⟩
    let j₀ := C.embedding none ⟨s, (ht 0).2⟩
    Tendsto (fun n => j n (m n)) atTop (𝓝 (j₀ (E x₀))) →
    (∀ R : ℝ, 0 ≤ R →
      (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ Metric.closedBall (m n) R,
        ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ Metric.closedBall (m n) R,
        ∃ z ∈ Metric.closedBall (E x₀) (R + 2), dist (j n ξ) (j₀ z) < ε) →
    ∃ L : B.MarkedSpatialLimit (D.1 ∘ ns) s (fun n => (m n).val) g x₀,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧
        ∀ K : Set L.limit.limit.M, IsCompact K →
        ∀ (c d : ℝ), a + 1 < c → d < b → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
        letI := H.connected
        let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
        ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v ∈ Icc c d,
          |curvDerivNorm k (B.metric (D.1 (ns (L.limit.subseq (θ n)))) v)
            (L.limit.maps.map (θ n) x) -
            curvDerivNorm k g (Φ v ((Φ s).symm (L.identification x)))| < ε := by
  let := H.connected
  intro C E j j₀ hm hball
  obtain ⟨L, θ, hθ, htrack⟩ := H.firstBlowup_exists_parabolic_spatial_marking hB hdom e he
    hb q hW hT D hns s hs hsa ht htw x₀ m hm hball
  refine ⟨L, θ, hθ, ?_⟩
  intro K hK c d hc hd k ε hε
  let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
  let τ (v : Icc c d) : Ioo a b := ⟨v,(lt_add_one a).trans (hc.trans_le v.2.1),v.2.2.trans_lt hd⟩
  let T := L.limit.limit.M × Icc c d
  let X (x : L.limit.limit.M) := (Φ s).symm (L.identification x)
  let y (z : T) := Φ z.2 (X z.1)
  let F (n : ℕ) (z : T) := curvDerivNorm k (B.metric (D.1 (ns (L.limit.subseq (θ n)))) z.2)
    (L.limit.maps.map (θ n) z.1)
  have hP : Continuous y :=
    (SteadyTranslation.smooth_action g (-f) H.complete H.steady).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        ((Φ s).symm.contMDiff.continuous.comp
          (L.identification.contMDiff.continuous.comp continuous_fst)))
  have hconst : MetricCInfConvergenceOnCompacts (fun _ : ℕ => g) g g := by
    intro A _ n δ hδ
    exact ⟨0, fun _ _ => by rwa [metricDerivNormSupOn_self]⟩
  let : TopologicalSpace.MetrizableSpace L.limit.limit.M :=
    _root_.Manifold.metrizableSpace I₄ L.limit.limit.M
  have hu := eventually_uniform_of_hereditary_moving (K := K ×ˢ (univ : Set (Icc c d)))
    (hK.prod isCompact_univ) F (fun z => curvDerivNorm k g (y z)) (fun κ hκ p w _ _ hseq => by
      let labels (n : ℕ) := L.limit.maps.map (θ (κ n)) (p n).1
      let κ' := ns ∘ L.limit.subseq ∘ θ ∘ κ
      have hk := hns.comp (L.limit.strictMono.comp (hθ.comp hκ))
      have hy := htrack κ hκ w.1 (fun n => (p n).1) ((continuous_fst.tendsto _).comp hseq)
        (τ w.2) (hc.trans_le w.2.2.1) (fun n => τ (p n).2)
        (((continuous_subtype_val.comp continuous_snd).tendsto _).comp hseq)
      have hclosed := H.firstBlowup_tendsto_steady_curvature hB hdom e he hb q hW hT D
        (κ := κ') hk (xs := labels) (rs := fun n => τ (p n).2) (τ w.2)
        (hc.trans_le w.2.2.1) (X w.1) hy k
      have hg := tendsto_curvature_norm_of_metric_limit (d := 4) rfl hconst
        ((hP.tendsto _).comp hseq) k
      change Tendsto (fun n => F (κ n) (p n)) atTop (𝓝 (curvDerivNorm k g (y w))) at hclosed
      change Tendsto (fun n => curvDerivNorm k g (y (p n))) atTop
        (𝓝 (curvDerivNorm k g (y w))) at hg
      simpa only [sub_self] using hclosed.sub hg) hε
  exact hu.mono fun n hn x hx v hv => hn (x, ⟨v,hv⟩) ⟨hx, mem_univ _⟩

end BryantBlueprint.SmoothCylindricalModel
