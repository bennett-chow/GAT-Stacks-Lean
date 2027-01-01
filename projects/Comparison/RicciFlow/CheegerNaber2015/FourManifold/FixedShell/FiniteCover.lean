/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Assemble

/-! An aligned finite harmonic cover from original charts at moving marked centers. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {U : TopologicalSpace.Opens Y}
  [ChartedSpace (Euc n) U] [IsManifold (𝓡 n) ∞ U]
  [SigmaCompactSpace U] [ConnectedSpace U] [T2Space (TangentBundle (𝓡 n) U)]

/-- Fixed-radius chart seeds with prescribed GH markings suffice to align a simultaneous
finite chart cover on a compact part of the limit. -/
theorem exists_regularChartCover_of_moving_seeds [NeZero (Module.finrank ℝ (Euc n))]
    (q : SmoothRiemannianMetric (𝓡 n) U)
    (hq : ∀ y : U, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf q z w = edist z w)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p : ∀ i, M i) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    (b : Y) {K : Set Y} (hK : IsCompact K) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b,
      (∀ y : K, Nonempty (MovingChartSeed g p b y.val U C.map C.error)) →
      ∃ (T : Finset K) (σ : ℕ → ℕ)
        (R : RegularChartFamily T U (fun i => M (σ i)) (fun i => g (σ i))),
        StrictMono σ ∧ IsRegularChartCover q R (fun i => p (σ i)) (fun i => C.map (σ i)) K := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C seed
  let S (y : K) := (seed y).some
  let V (y : K) := ball y.val ((S y).radius / 8192)
  have cov : K ⊆ ⋃ y : K, V y := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩,
    mem_ball_self (div_pos (S ⟨y, hy⟩).radius_pos (by norm_num))⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) cov
  have hT' : K ⊆ ⋃ j : T, V j.val := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hT hz)
    obtain ⟨hjT, hv⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjT⟩, hv⟩
  have hall := eventually_all.mpr (fun j : T => (S j.val).charts)
  obtain ⟨ψ, hψ, hch⟩ := extraction_forall_of_eventually (fun _ : ℕ => hall)
  choose φ H using (fun (j : T) i => hch i j)
  obtain ⟨σ, R, hσ, Hcov⟩ := exists_regularChartCover_of_marked_charts q hq
    (fun i => g (ψ i)) (fun i => p (ψ i)) (fun (j : T) i => (S j.val).center (ψ i)) φ
    (hη.comp hψ.tendsto_atTop) (fun i => hRic (ψ i)) b (fun j : T => j.val.val)
    (fun j => (S j.val).radius) (fun j => (S j.val).radius_pos) (fun j => (S j.val).radius_le)
    (fun j => (S j.val).ball_regular) H hK (fun j => j.val.property) hT' (C.reindex ψ hψ)
    (fun j => hψ.tendsto_atTop.eventually (S j.val).center_bounded)
    (fun j => hψ.tendsto_atTop.eventually (S j.val).center_close)
  exact ⟨T, ψ ∘ σ, R, hψ.comp hσ, Hcov⟩

end DifferentialGeometry.HarmonicRadius
