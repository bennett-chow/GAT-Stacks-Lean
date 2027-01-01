/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.ParameterIsometry
import RicciFlow.CheegerNaber2015.HarmonicRadius.SmoothLimit.Regularity

/-! Smooth alignment with a regular open region of an arbitrary proper metric limit. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {r m L : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)}

theorem exists_smooth_alignment_in_regular_region (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {a s t : ℝ} (ht : 0 < t) (hta : t < a) (has : a < s) (hsr : s < r) (hmar : L * a < s * m / 3)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hRic : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ η i)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (U : TopologicalSpace.Opens Y)
    [ChartedSpace (Euc n) U] [IsManifold (𝓡 n) ∞ U] [SigmaCompactSpace U] [ConnectedSpace U]
    [T2Space (TangentBundle (𝓡 n) U)] (q : SmoothRiemannianMetric (𝓡 n) U)
    (hq : ∀ y : U, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf q z w = edist z w)
    (f : ℕ → closedBall (0 : Euc n) a → Y) (p : Y) {B : ℝ}
    (hb : ∀ i x, dist (f i x) p ≤ B) (hBU : closedBall p B ⊆ U)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hf : ∀ i x z, |dist (f i x) (f i z) -
      (riemannianEDistOf (g i) (φ i x) (φ i z)).toReal| ≤ δ i) :
    ∃ (σ : ℕ → ℕ) (e : OpenPartialHomeomorph (Euc n) U), StrictMono σ ∧
      e.source = ball (0 : Euc n) a ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      TendstoUniformlyOn (fun i (x : closedBall (0 : Euc n) a) => f (σ i) x)
        (fun x => (e x.val : Y)) atTop {x | x.val ∈ closedBall (0 : Euc n) t} ∧
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : Euc n) t, ∀ v w : Euc n,
        |q.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) -
          pullbackMetricCoefficients (g (σ i)) (φ (σ i)) x v w|
          ≤ ε * ‖v‖ * ‖w‖ := by
  have ha := ht.trans hta
  obtain ⟨σ, G, H, _⟩ := exists_weaklyRicciFlat_holder_chartLimit hr h hη hRic
  obtain ⟨τ, F, hτ, hLip, hconv, hd⟩ := H.toIsSobolevChartLimit.exists_uniform_parameter_comparison
    ha has hsr hmar p f hb hδ hf
  have hmem (z : closedBall (0 : Euc n) a) : F z ∈ U :=
    hBU (isClosed_closedBall.mem_of_tendsto (hconv.tendsto_at z)
      (Eventually.of_forall fun i => hb (σ (τ i)) z))
  let P (z : closedBall (0 : Euc n) a) : U := ⟨F z, hmem z⟩
  obtain ⟨e, he, heF, hes, hinv, hD⟩ := exists_smooth_manifold_parameter_isometry q hq ha has hsr
    (h 0).ellipticity.lower_pos G H.symmetric (fun z v => (H.elliptic z v).1)
    (H.smooth_covariant (hη.comp H.strictMono.tendsto_atTop) (fun i => hRic (σ i)))
    P (hLip.continuous.subtype_mk _) hd
  refine ⟨σ ∘ τ, e, H.strictMono.comp hτ, he, hes, hinv, ?_, fun ε hε => ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη'
    filter_upwards [Metric.tendstoUniformly_iff.mp hconv η hη'] with i hi
    intro z hz
    change dist (e z.val : Y) (f (σ (τ i)) z) < η
    rw [heF z (closedBall_subset_ball hta hz)]
    exact hi z
  let inc := innerParameter (n := n) (hta.trans (has.trans hsr))
  let K := range inc
  have hi : Continuous inc :=
    continuous_inclusion (closedBall_subset_ball (hta.trans (has.trans hsr)))
  have hK : IsCompact K := isCompact_range hi
  have hmetric := Metric.tendstoUniformlyOn_iff.mp (H.locallyUniform K hK) ε hε
  filter_upwards [hτ.tendsto_atTop.eventually hmetric] with i hi'
  intro x hx v w
  let z : closedBall (0 : Euc n) t := ⟨x, hx⟩
  have hdist := hi' (inc z) (mem_range_self z)
  rw [hD x (closedBall_subset_ball hta hx)]
  let A : MetricCoefficients n := G (inc z) -
    pullbackMetricCoefficients (g (σ (τ i))) (φ (σ (τ i))) x
  have hnorm : ‖A‖ < ε := by
    rw [dist_eq_norm] at hdist
    change ‖G (inc z) -
      pullbackMetricCoefficients (g (σ (τ i))) (φ (σ (τ i))) (inc z).val‖ < ε at hdist
    dsimp [A, inc, z, innerParameter, inclusion] at *
    exact hdist
  change ‖A v w‖ ≤ ε * ‖v‖ * ‖w‖
  calc
    ‖A v w‖ ≤ ‖A v‖ * ‖w‖ := (A v).le_opNorm w
    _ ≤ ‖A‖ * ‖v‖ * ‖w‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)
    _ ≤ _ := by gcongr

end DifferentialGeometry.HarmonicRadius
