/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentRealization
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedInverse
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedScaleSelection
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Curvature.RicciLowerScaling

/-! Proper subsequential tangents at every point of an actual Ricci-lower-bounded limit.
Source: CN arXiv v10 Section 2.1, equation (2.2); BBI Theorem 8.1.10.
Tangent existence follows from the actual source compactness construction; no
volume noncollapse, uniqueness or metric-cone structure is assumed. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Filter DifferentialGeometry
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every point of an actual Ricci-lower-bounded pointed limit has a proper
subsequential tangent. No volume noncollapse or cone-structure assertion is needed. -/
theorem exists_proper_tangent_of_riemannian_limit
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))]
    [∀ n, SigmaCompactSpace (M n)] [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {q : ℝ} (hq : 0 ≤ q)
    (hRic : ∀ n, BonnetMyers.RicciBoundedBelow (g n)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [mY : PseudoMetricSpace Y] (p x : Y)
    (h :
      let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
      let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (z : T), Metric.IsTangentCone x z := by
  let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
  let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
  obtain ⟨σ, _, a, _, hrec⟩ := h.exists_recentered_subsequence x
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let δ : ℕ → ℝ := fun n => r n / 2
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  have hr1 : ∀ n, r n ≤ 1 := by
    intro n
    change 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hδ : ∀ n, 0 < δ n := fun n => half_pos (hr n)
  have hδR : ∀ n, δ n < R n := by
    intro n
    have h1 := hr1 n
    have h2 := Nat.cast_nonneg (α := ℝ) n
    dsimp [δ, R]
    linarith
  have hrzero : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδzero : Tendsto δ atTop (𝓝 0) := by simpa using hrzero.div_const 2
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  obtain ⟨φ, _, hf⟩ := hrec.exists_rescaled_approximations
    (fun n => (r n)⁻¹) (fun n => inv_pos.mpr (hr n)) (fun n => 2 * R n) δ
    (fun n => mul_pos (by norm_num) (hR n)) hδ
  choose f hfbase hfdist hfdense using hf
  have hinverse (k : ℕ) := @Metric.exists_pointed_approximation_inverse
    (M (σ (φ k))) Y
    ((g (σ (φ k))).toPseudoMetricSpace.rescale (r k)⁻¹ (inv_pos.mpr (hr k)))
    (mY.rescale (r k)⁻¹ (inv_pos.mpr (hr k))) (a (φ k)) x (R k) (δ k)
    (hR k) (hδ k) (hδR k) (f k) (hfbase k) (hfdist k) (hfdense k)
  choose F hbase hdist hdense using hinverse
  let G := fun k => scaleMetric ((r k)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr k)))
    (g (σ (φ k)))
  have hG : ∀ k, RiemannianMetricComplete (G k) := fun k => (hg (σ (φ k))).scaleMetric _ _
  have hGRic : ∀ k, BonnetMyers.RicciBoundedBelow (G k)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro k
    have hc : 1 ≤ (r k)⁻¹ ^ 2 := by
      dsimp [r]
      simp only [one_div, inv_inv]
      have := Nat.cast_nonneg (α := ℝ) k
      nlinarith
    have hlow : BonnetMyers.RicciBoundedBelow (g (σ (φ k)))
        (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)) := by
      simpa only [mul_neg] using hRic (σ (φ k))
    simpa only [G, mul_neg] using hlow.scaleMetric_of_one_le (by positivity) ((r k)⁻¹ ^ 2) hc
  let S : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hS : ∀ n, 1 < S n := fun n => by dsimp [S]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hSmono : StrictMono S := by
    intro i j hij
    have hcast : (i : ℝ) < j := by exact_mod_cast hij
    dsimp [S]
    linarith
  have hStop : Tendsto S atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [S]; linarith
    · exact tendsto_natCast_atTop_atTop
  obtain ⟨ψ, hψ, T, mT, pT, z, hT⟩ := exists_pointed_riemannian_limit
    (fun k => M (σ (φ k))) G hG (fun k => a (φ k)) hq S hS hSmono hStop hGRic
  let mG := fun k => (g (σ (φ k))).toPseudoMetricSpace.rescale (r k)⁻¹ (inv_pos.mpr (hr k))
  have heq : (fun n => (G (ψ n)).toPseudoMetricSpace) = (fun n => mG (ψ n)) :=
    funext fun n => SmoothRiemannianMetric.toPseudoMetricSpace_tangent_scale
      (g (σ (φ (ψ n)))) (r (ψ n)) (hr (ψ n))
  have hT' : @Metric.TendstoPointedGromovHausdorff (fun n => M (σ (φ (ψ n))))
      (fun n => mG (ψ n)) (fun n => a (φ (ψ n))) T _ z :=
    Eq.mp (congrArg (fun m => @Metric.TendstoPointedGromovHausdorff
      (fun n => M (σ (φ (ψ n)))) m (fun n => a (φ (ψ n))) T _ z) heq) hT
  refine ⟨T, mT, pT, z, r ∘ ψ, fun n => hr (ψ n), hrzero.comp hψ.tendsto_atTop, ?_⟩
  exact @Metric.tendstoPointedGromovHausdorff_of_approximation_chain
    (fun _ => Y) (fun n => M (σ (φ (ψ n))))
    (fun n => mY.rescale (r (ψ n))⁻¹ (inv_pos.mpr (hr (ψ n))))
    (fun n => mG (ψ n)) (fun _ => x) (fun n => a (φ (ψ n))) T _ z hT'
    (R ∘ ψ) (fun n => 4 * δ (ψ n)) (fun n => hR (ψ n))
    (hRtop.comp hψ.tendsto_atTop)
    (by simpa using tendsto_const_nhds.mul (hδzero.comp hψ.tendsto_atTop))
    (fun n => F (ψ n)) (fun n => hbase (ψ n)) (fun n => hdist (ψ n)) (fun n => hdense (ψ n))
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
