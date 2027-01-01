/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingMeanValue

/-! # Row balls about a chart point lie in the chart image of a prescribed neighbourhood

A helper of `CodimTwoTdrrmRowRadiusRatioLocalLowerProof.lean`. This is the ball capture of
`sliceChartBall` (`LimitFromStrongSplittingMeanValue.lean`), for one point `z` and with the
neighbourhood `U₀ ∋ z` prescribed: eventually the time-`(T + t)` row ball of a fixed radius
about `chartᵢ z` lies in `chartᵢ '' U₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- **Ball capture into a prescribed neighbourhood.** If `z ∈ U₀`, `U₀` open and contained
in a compact `K`, then for some `R > 0`, eventually
`B_{gᵢ(Tᵢ + t)}(chartᵢ z, R) ⊆ chartᵢ '' U₀`. -/
theorem SliceConvergence.eventually_ball_subset_image [T2Space N]
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g) (z : N) {U₀ : Set N}
    (hU₀ : IsOpen U₀) (hzU : z ∈ U₀) {K : Set N} (hK : IsCompact K) (hUK : U₀ ⊆ K) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop,
      riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) R ⊆
        L.chart i '' U₀ := by
  obtain ⟨R₀, hR₀, hsub⟩ := exists_riemannianBallOf_subset_of_mem_nhds g z (hU₀.mem_nhds hzU)
  set R : ℝ := R₀ / 2 with hRdef
  have hR : 0 < R := half_pos hR₀
  have hRsub : riemannianClosedBallOf g z R ⊆ U₀ := by
    intro w hw
    refine hsub ?_
    change riemannianEDistOf g z w < ENNReal.ofReal R₀
    exact lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff hR₀).mpr (half_lt_self hR₀))
  have hcpt : IsCompact (riemannianClosedBallOf g z R) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (hRsub.trans hUK)
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [L.eventually_chartComparable hK] with i hi
  set G := (X (φ i)).S.base.metric ((X (φ i)).T + t) with hG
  let U : TopologicalSpace.Opens N := ⟨U₀, hU₀⟩
  let f' : U → (X (φ i)).M := fun x => L.chart i x
  have hf' : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ f' :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U
      (fun x => hi.isLocalDiffeomorphAt L hd (hUK x.2))
  have hinj' : Function.Injective f' := fun x y hxy =>
    Subtype.ext (L.chart_injOn i (hi.1 (hUK x.2)) (hi.1 (hUK y.2)) hxy)
  have hlow : ∀ x : U, x.val ∈ riemannianClosedBallOf g z R → ∀ v : TangentSpace (𝓡 d) x,
      g.inner x.val v v ≤ 2 ^ 2 * G.inner (f' x) (mfderiv (𝓡 d) 𝓘(ℝ, E) f' x v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) f' x v) := by
    intro x _ v
    rw [DifferentialGeometry.mfderiv_restrict_open (L.chart i) U x]
    have h1 := (hi.2 x.val (hUK x.2) v).1
    have h0 := metric_inner_self_nonneg G (L.chart i x)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v)
    change g.inner x.val v v ≤ 2 ^ 2 * G.inner (L.chart i x)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x.val v)
    nlinarith
  have h := DifferentialGeometry.Geometry.Metric.ball_subset_image_of_metric_lower_on_opens
    G g U f' hf' hinj' ⟨z, hzU⟩ hR two_pos hcpt hRsub hlow
  intro y hy
  obtain ⟨x, _, hxy⟩ := h hy
  exact ⟨x.val, x.2, hxy⟩

end RicciFlow.Bamler.Structure
