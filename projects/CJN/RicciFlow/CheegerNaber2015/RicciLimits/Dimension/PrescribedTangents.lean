/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ShrinkingCompactness
import RicciFlow.Geometry.Metric.GHSimilarity

/-! Compactness of rescalings of an actual Ricci limit at prescribed scales and points. -/
noncomputable section
open Metric Filter Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- For any prescribed positive units at most one there is a subsequential pointed limit
of the rescaled limit space at the prescribed point. The original sequence is used to
establish compactness. This also applies to arbitrarily chosen shrinking units. -/
theorem exists_prescribed_rescaling_limit {n : ℕ} (hn : 0 < n) (M : ℕ → Type*)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {X : Type*} [MetricSpace X] (p x : X)
    (hlim : letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
              fun i => Manifold.metrizableSpace (𝓡 n) (M i)
            letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
            TendstoPointedGromovHausdorff M o p)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (z : T),
      TendstoPointedGromovHausdorff
        (fun i => RescaledSpace ⟨(r (φ i))⁻¹, inv_pos.mpr (hr (φ i))⟩ X)
        (fun _ => x) z := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  obtain ⟨σ, _, a, _, hrec⟩ := hlim.exists_recentered_subsequence x
  let R := fun i : ℕ => (i : ℝ) + 1
  let δ := fun i : ℕ => 1 / ((i : ℝ) + 1) / 2
  have hR i : 0 < R i := by dsimp [R]; positivity
  have hδ i : 0 < δ i := by dsimp [δ]; positivity
  have hδR i : δ i < R i := by
    have h := Nat.cast_nonneg (α := ℝ) i
    have h' : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    dsimp [δ, R]
    linarith
  have hδzero : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨φ, _, hF⟩ := hrec.exists_rescaled_approximations (fun i => (r i)⁻¹)
    (fun i => inv_pos.mpr (hr i)) (fun i => 2 * R i) δ (fun i => by dsimp [R]; positivity) hδ
  choose F hbase hdist hdense using hF
  have hinv i := @Metric.exists_pointed_approximation_inverse (M (σ (φ i))) X
    ((g (σ (φ i))).toPseudoMetricSpace.rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
    ((inferInstance : PseudoMetricSpace X).rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
    (a (φ i)) x (R i) (δ i) (hR i) (hδ i) (hδR i) (F i) (hbase i) (hdist i) (hdense i)
  choose G hG₀ hGd hGn using hinv
  obtain ⟨ψ, hψ, T, mT, pT, z, hT⟩ := exists_pointed_limit_at_scales
    (fun i => M (σ (φ i))) hn (fun i => g (σ (φ i))) (fun i => hg (σ (φ i)))
    (fun i => hRic (σ (φ i))) (fun i => a (φ i)) hr hr₁
  exact ⟨ψ, hψ, T, mT, pT, z,
    @Metric.tendstoPointedGromovHausdorff_of_approximation_chain
      (fun i => RescaledSpace ⟨(r (ψ i))⁻¹, inv_pos.mpr (hr (ψ i))⟩ X)
      (fun i => M (σ (φ (ψ i)))) inferInstance
      (fun i => ((g (σ (φ (ψ i)))).metricSpaceAtScale _ (hr (ψ i))).toPseudoMetricSpace)
      (fun _ => x) (fun i => a (φ (ψ i))) T _ z hT (R ∘ ψ) (fun i => 4 * δ (ψ i))
      (fun i => hR (ψ i)) (hRtop.comp hψ.tendsto_atTop)
      (by simpa using tendsto_const_nhds.mul (hδzero.comp hψ.tendsto_atTop))
      (fun i => G (ψ i)) (fun i => hG₀ (ψ i)) (fun i => hGd (ψ i)) (fun i => hGn (ψ i))⟩
end DifferentialGeometry
