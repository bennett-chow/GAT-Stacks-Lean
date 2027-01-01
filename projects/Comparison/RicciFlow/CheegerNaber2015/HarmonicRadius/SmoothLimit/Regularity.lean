/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.SmoothLimit.MatrixJets

/-! # Smoothness of the actual limiting metric when the invariant Ricci norm tends to zero -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff NNReal Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature Tensor0SBundle

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}
    [NeZero (Module.finrank ℝ (Coordinates n))]

local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem IsHolderChartLimit.all_metric_jets_of_inverseEquation (H : IsHolderChartLimit h σ G)
    (hEq : ∀ i j, HasCoordinateDivergence (ball 0 r)
      (coordinateFlux (limitInverseEntry G) (limitInverseEntry G i j))
      (inverseBochnerSource (limitInverseEntry G) (limitConnection G) i j)) {α : ℝ≥0}
    (hα : 0 < α) (hα' : α < 1) (k : ℕ) :
    (∀ i j, HasHolderJet α (ball 0 r) (k + 1) (limitEntry G i j)) ∧
      ∀ i j, HasHolderJet α (ball 0 r) (k + 1) (limitInverseEntry G i j) := by
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let _ : NeZero n := ⟨hdim ▸ NeZero.ne (Module.finrank ℝ (Coordinates n))⟩
  let A := limitInverseEntry G
  let Q := limitEntry G
  let B := standardPrincipal (modelBasis n) A
  have hB x (hx : x ∈ ball 0 r) : Matrix.PosDef (fun i j => B i j x) :=
    standardPrincipal_posDef (modelBasis n) (H.posDef_inverse hx)
  have hstd i j : HasFrameDivergence (EuclideanSpace.basisFun (Fin n) ℝ) (ball 0 r)
      (frameFlux (EuclideanSpace.basisFun (Fin n) ℝ) B (A i j))
      (inverseBochnerSource A (limitConnection G) i j) :=
    (show HasFrameDivergence (modelBasis n) (ball 0 r)
      (frameFlux (modelBasis n) A (A i j)) _ from hEq i j).to_standard
  induction k with
  | zero =>
    have hQ := H.first_covariant_jet hα hα'
    refine ⟨hQ, hasHolderJet_inverse_of_first_order_identity isOpen_ball hα hQ
      (fun i j => locallyHolderOn_of_contDiffOn_one isOpen_ball (H.contDiff_inverse i j) hα'.le)
      (fun i j => (H.contDiff_inverse i j).differentiableOn one_ne_zero)
      (fun _ hx v i j => H.partial_inverse hx v i j)⟩
  | succ k ih =>
    obtain ⟨hQ, hA⟩ := ih
    have hA' i j : HasHolderJet α (ball 0 r) (k + 2) (A i j) :=
      hasHolderJet_succ_of_weak_elliptic isOpen_ball hα hα' k hB
        (hasHolderJet_standardPrincipal isOpen_ball hα (modelBasis n) hA)
        (hA i j) (hasHolderJet_inverseBochnerSource isOpen_ball hα hQ hA i j) (hstd i j)
    exact ⟨hasHolderJet_inverse_of_first_order_identity isOpen_ball hα hA' hQ
      (fun i j => (H.contDiff i j).differentiableOn one_ne_zero)
      (fun _ hx v i j => H.partial_covariant hx v i j), hA'⟩

variable [∀ i, SigmaCompactSpace (M i)]

theorem IsHolderChartLimit.smooth_covariant (H : IsHolderChartLimit h σ G)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g (σ s)) (φ (σ s) z) 2 (metricRicciAt (g (σ s)) (φ (σ s) z))) ≤ e s)
    (i j : I) : ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 r) := by
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < α := by norm_num [α]
  have hα' : α < 1 := by norm_num [α]
  rw [contDiffOn_infty]
  intro k
  have hk := (H.all_metric_jets_of_inverseEquation (H.inverseEquation he hR) hα hα' k).1 i j
  exact hk.prev.contDiffOn isOpen_ball hα

theorem exists_smooth_weaklyRicciFlat_chartLimit (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ e s) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)),
      IsHolderChartLimit h σ G ∧ IsWeaklyRicciFlat G ∧
        ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 r) := by
  obtain ⟨σ, G, H, hw⟩ := exists_weaklyRicciFlat_holder_chartLimit hr h he hR
  exact ⟨σ, G, H, hw, H.smooth_covariant (he.comp H.strictMono.tendsto_atTop) (fun s => hR (σ s))⟩

end DifferentialGeometry.HarmonicRadius
