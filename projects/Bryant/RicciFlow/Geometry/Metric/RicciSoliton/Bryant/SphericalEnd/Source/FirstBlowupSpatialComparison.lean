/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSmoothConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric

/-! # Smooth local metric comparison in the original closed and steady manifolds -/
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

include H hB he in
/-- At a fixed time, the comparison maps in any first-limit chart are actual smooth
spatial embeddings into the steady manifold and into the rescaled original closed
manifolds. Their pulled-back metrics converge in every covariant-derivative seminorm
on every compact subset of the common domain. -/
theorem firstBlowup_spatial_comparison
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
    (K : ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (s : K.lim.times) (hs : (s : ℝ) < b) (y : K.lim.Carrier) :
    let t₀ : Iio (0 : ℝ) := ⟨s,P.subset (hW (K.lim.times_subset s.2))⟩
    let π : K.lim.Carrier → M := fun x => (e t₀).symm (K.lim.slice s x).val
    Function.Injective π ∧ ∃ hπ : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ π,
      localPullMetric g π hπ = K.lim.metric s ∧
      ∀ L : Set K.lim.Carrier, IsCompact L → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ hn : (s : ℝ) ∈ (K.chart n).times,
          let σ : K.lim.Carrier → S.Space :=
            fun x => ((K.chart n).slice ⟨s,hn⟩ (K.toCarrier n x)).val
          Function.Injective σ ∧ ∃ hσ : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ σ,
            metricDerivNormSupOn L m (localPullMetric (B.metric (ρ n) s) σ hσ)
              (localPullMetric g π hπ) (localPullMetric g π hπ) < ε := by
  intro t₀ π
  obtain ⟨_,hj,hπ,hmetric⟩ := H.limitChart_pullMetric hB hdom e he hb q hW hT K.lim s hs y
  refine ⟨hj,hπ,hmetric,?_⟩
  intro L hL m ε hε
  have hh := K.metric_tendsto L hL s s (by simpa only [Icc_self,singleton_subset_iff] using s.2)
    m ε hε
  filter_upwards [hh,K.eventually_embedding] with n hn hemb
  obtain ⟨hmap,hclose⟩ := hn
  let st : (K.chart n).times := ⟨s,hemb.1 s.2⟩
  let j : (K.chart n).Carrier → S.Space := fun x => ((K.chart n).slice st x).val
  obtain ⟨_,hinj,hj,hg⟩ := B.stageChart_pullMetric B.rescaled (ρ n) (K.chart n) st hs
    (K.toCarrier n y)
  have hσ : IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (j ∘ K.toCarrier n) := fun x =>
    (hmap x).comp (hg := hj (K.toCarrier n x))
  refine ⟨st.2,hinj.comp hemb.2.1,hσ,?_⟩
  have hc := hclose s ⟨le_rfl,le_rfl⟩
  change metricDerivNormSupOn L m (localPullMetric (B.metric (ρ n) s) (j ∘ K.toCarrier n) hσ)
    (localPullMetric g π hπ) (localPullMetric g π hπ) < ε
  rw [← localPullMetric_comp _ j (K.toCarrier n) hj hmap hσ, hmetric, hg]
  exact hc

end BryantBlueprint.SmoothCylindricalModel
