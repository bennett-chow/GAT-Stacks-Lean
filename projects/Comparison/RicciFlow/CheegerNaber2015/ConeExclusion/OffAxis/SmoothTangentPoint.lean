/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.FiniteRegularity
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.EventualRicci

/-! Smooth Ricci-flat distance charts at points with one Euclidean tangent. -/
noncomputable section
open Manifold Metric Filter Set
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- In an original sequence with globally vanishing Ricci norm, a single Euclidean
tangent identifies a genuine smooth Ricci-flat chart for the limiting ambient distance. -/
theorem exists_ricciFlat_modelChart_of_euclidean_tangent {n : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {X : Type*} [MetricSpace X] [ProperSpace X] (b x : X) (ht : IsTangentCone x (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b →
    ∃ A : RiemannianModelChart n x, A.chart x = 0 ∧
      ∀ y ∈ A.chart.target, ricciTensor A.modelMetric y = 0 := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro H
  obtain ⟨σ, hσ, q, _, hrec⟩ := H.exists_recentered_subsequence x
  obtain ⟨φ, hφ, hgood⟩ := extraction_forall_of_eventually fun _ : ℕ =>
    hσ.tendsto_atTop.eventually (hRic.and (hδ.eventually_lt_const zero_lt_one))
  let τ := σ ∘ φ
  have hτ : StrictMono τ := hσ.comp hφ
  obtain ⟨R, hR, ε, hε, hε₁, Hε⟩ := exists_euclidean_harmonic_chart_criterion.{u} hn
  obtain ⟨r, hr, hr₁, hchart⟩ := eventually_hasEllipticChart_of_euclidean_tangent_and_criterion
    hR hε hε hε₁ Hε (fun i => M (τ i)) (fun i => g (τ i)) (fun i => hg (τ i))
    (fun i => q (φ i)) (C := 1) (fun i z => ((hgood i).1 z).trans (hgood i).2.le)
    x ht (hrec.comp hφ.tendsto_atTop)
  obtain ⟨ρ, hρ, hch⟩ := extraction_forall_of_eventually fun _ : ℕ => hchart
  choose F hF using hch
  let μ := τ ∘ ρ
  have hμ : StrictMono μ := hτ.comp hρ
  have hsrc i (z : coordinateBall n r) :
      Real.sqrt (normSq0S (g (μ i)) (F i z) 2 (metricRicciAt (g (μ i)) (F i z))) ≤ δ (μ i) :=
    (hgood (ρ i)).1 _
  obtain ⟨γ, Q, hQ, hW, ⟨C⟩⟩ := exists_weaklyRicciFlat_holder_metricCoefficientChart
    hr₁ hF (hδ.comp hμ.tendsto_atTop) hsrc (a := r / 64) (s := r / 2)
    (by positivity) (by linarith) (half_lt_self hr) (by linarith)
    x (hrec.comp (hφ.comp hρ).tendsto_atTop)
  exact C.exists_ricciFlat_modelChart (half_pos hr) (half_lt_self hr)
    (by norm_num : (0 : ℝ) < 1 / 2) hQ.symmetric (fun z v => (hQ.elliptic z v).1)
    (hQ.smooth_covariant (hδ.comp (hμ.comp hQ.strictMono).tendsto_atTop)
      (fun i => hsrc (γ i))) hW

end DifferentialGeometry
