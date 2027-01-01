/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.DistanceSupportCompactLocal
import RicciFlow.Geometry.Flow.RicciFlow.MetricExtensionLocal
import RicciFlow.Analysis.Parabolic.OnePointComparison
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-!
# Distance upper supports on a closed Ricci-flow slab of a noncompact manifold

The localized form of Bamler I's `exists_joint_distance_upper_support_Icc_of_ricci_le_on_ball`
(`ClosedDistanceSupport.lean`). The manifold is σ-compact and Hausdorff; it need not be compact,
connected or complete. Instead, the distance balls of radius `ρ₁` around the centre at all
times of the slab lie in one compact set. The metric family is only locally smoothly extendible
across the closed slab, and the Ricci flow equation is assumed only on the slab.

The support is jointly smooth at the contact point and lies above the actual distance on a
spacetime neighbourhood within the slab, which is what the quartic barrier consumes.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open scoped Topology ContDiff ENNReal Manifold

namespace RicciFlow.Geometry.LocalBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Distance upper support on a closed slab, localized.** For a metric family locally
smoothly extendible across `[a, b]`, solving the Ricci flow equation on `[a, b]`, whose
`ρ₁`-balls around `O` lie in a fixed compact set at all times of the slab, every point `x` with
`R ≤ d_t(O, x) < ρ₁` has a jointly smooth upper support with unit gradient and
`∂ₜ - Δ ≥ -(2(n-1)c²/R + KR)`, given `Ric_t ≤ K` on the `R`-ball. -/
theorem exists_joint_distance_upper_support_Icc_of_isCompact
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (hab : a < b)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    (hpde : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w) ((-2 : ℝ) * ricciTensor (g r) x v w)
        (Icc a b) r)
    (ht : t ∈ Icc a b) (O : M) {R K ρ₁ : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    {C : Set M} (hC : IsCompact C)
    (hballC : ∀ s ∈ Icc a b, {y | riemannianEDistOf (g s) O y < ENNReal.ofReal ρ₁} ⊆ C)
    (hRic : ∀ y : M, riemannianEDistOf (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (g t) y v v ≤ K * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (g t) O x).toReal)
    (hxρ : riemannianEDistOf (g t) O x < ENNReal.ofReal ρ₁) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (g t) O x).toReal ∧
      (g t).inner x (gradientFun (g t) (ρ t) x) (gradientFun (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        heatOperator g ρ t x ∧
      ∀ᶠ p : ℝ × M in 𝓝[{p | p.1 ∈ Icc a b}] (t, x),
        riemannianEDistOf (g p.1) O p.2 ≤ ENNReal.ofReal (ρ p.1 p.2) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨ε, hε, N, hN, hCN, G, hG, hGg⟩ :=
    exists_metric_family_extension_near_isCompact g hab.le hg hC
  have htJ : t ∈ Ioo (a - ε) (b + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let DG := RealTimeInterval.openInterval (a - ε) (b + ε) a ⟨by linarith, by linarith⟩
  have hGS : MetricFamilySmoothOn DG G := metricFamilySmoothOn_of_contMDiffOn DG G hG
  have hGt : t ∈ DG.regular := htJ
  have hRicN : ∀ y ∈ N, ricciTensor (G t) y = ricciTensor (g t) y := fun y hy =>
    ricciTensor_eq_of_inner_eqOn (G t) (g t) hN (hGg t ht) hy
  have hEqN : ∀ y ∈ N, ∀ v : TangentSpace I y,
      deriv (fun s => (G s).inner y v v) t = -2 * ricciTensor (G t) y v v := by
    intro y hy v
    have hd := (hGS.hasDerivAt_inner hGt y v v).differentiableAt
    have hw := (hpde t ht y v v).congr (f₁ := fun s => (G s).inner y v v)
      (fun s hs => by rw [hGg s hs y hy]) (by rw [hGg t ht y hy])
    have he := hw.derivWithin (uniqueDiffOn_Icc hab t ht)
    rw [hd.derivWithin (uniqueDiffOn_Icc hab t ht)] at he
    rw [he, hRicN y hy]
  have hρ₁ : 0 < ρ₁ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hxρ)
  have hdeq : ∀ s ∈ Icc a b, ∀ y, (riemannianEDistOf (g s) O y < ENNReal.ofReal ρ₁ ∨
      riemannianEDistOf (G s) O y < ENNReal.ofReal ρ₁) →
        riemannianEDistOf (g s) O y = riemannianEDistOf (G s) O y := fun s hs y hy =>
    riemannianEDistOf_eq_of_local_eq (g s) (G s) O
      (fun q hq => (hGg s hs q (hCN (hballC s hs hq))).symm) hy
  obtain ⟨c, hc1, hc2⟩ := exists_between hxρ
  have hcfin : c ≠ ⊤ := ne_top_of_lt hc2
  have hρ₂ : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hcfin
  have hclosedG : {y | riemannianEDistOf (G t) O y ≤ ENNReal.ofReal c.toReal} ⊆
      {y | riemannianEDistOf (g t) O y < ENNReal.ofReal ρ₁} := by
    intro y hy
    have hy' : riemannianEDistOf (G t) O y < ENNReal.ofReal ρ₁ := by
      have h : riemannianEDistOf (G t) O y ≤ ENNReal.ofReal c.toReal := hy
      rw [hρ₂] at h
      exact h.trans_lt hc2
    change riemannianEDistOf (g t) O y < ENNReal.ofReal ρ₁
    rw [hdeq t ht y (Or.inr hy')]
    exact hy'
  have hcptG : IsCompact {y | riemannianEDistOf (G t) O y ≤ ENNReal.ofReal c.toReal} :=
    hC.of_isClosed_subset (isClosed_le (continuous_riemannianEDistOf (G t) O) continuous_const)
      (hclosedG.trans (hballC t ht))
  have hballN : {y | riemannianEDistOf (G t) O y ≤ ENNReal.ofReal c.toReal} ⊆ N :=
    (hclosedG.trans (hballC t ht)).trans hCN
  have hSR : ∀ y ∈ N, ∀ v : TangentSpace I y,
      -2 * ricciTensor (G t) y v v ≤ deriv (fun s => (G s).inner y v v) t :=
    fun y hy v => (hEqN y hy v).ge
  have hdfin : riemannianEDistOf (g t) O x ≠ ⊤ := ne_top_of_lt hxρ
  have hRρ₁ : ENNReal.ofReal R ≤ ENNReal.ofReal ρ₁ :=
    (ENNReal.ofReal_le_of_le_toReal hx).trans hxρ.le
  have hRicG : ∀ y : M, riemannianEDistOf (G t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (G t) y v v ≤ K * (G t).inner y v v := by
    intro y hy v
    have hy₁ : riemannianEDistOf (G t) O y < ENNReal.ofReal ρ₁ := hy.trans_le hRρ₁
    have hyg := hdeq t ht y (Or.inr hy₁)
    have hyN : y ∈ N := hCN (hballC t ht (show riemannianEDistOf (g t) O y < _ by
      rw [hyg]
      exact hy₁))
    rw [hRicN y hyN, hGg t ht y hyN]
    exact hRic y (by rw [hyg]; exact hy) v
  have hxG : riemannianEDistOf (G t) O x = riemannianEDistOf (g t) O x :=
    (hdeq t ht x (Or.inl hxρ)).symm
  obtain ⟨ρ, hjoint, hρx, hupper, hnorm, hbound⟩ :=
    exists_joint_distance_upper_support_of_isCompact_closedBall G isOpen_Ioo hG htJ hSR O hR hK
      hcptG hballN hRicG x (by rwa [hxG]) (by rw [hxG, hρ₂]; exact hc1)
  have hxN : x ∈ N := hCN (hballC t ht hxρ)
  have hGx : (G t).inner x = (g t).inner x := hGg t ht x hxN
  have hρt : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (ρ t) x :=
    (hjoint.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)
  refine ⟨ρ, hjoint, by rw [hρx, hxG], ?_, ?_, ?_⟩
  · rw [← gradientFun_congr_metric (I := I) (g t) (G t) (ρ t) hGx, ← hGx]
    exact hnorm
  · have hlap := laplacian_eq_of_inner_eqOn (G t) (g t) hN (hGg t ht) hxN hρt
    change _ ≤ deriv (fun s => ρ s x) t - laplacian (LeviCivita (g t)) (g t) (ρ t) x
    rw [← hlap]
    exact hbound
  · have hρlt : ρ t x < ρ₁ := by
      rw [hρx, hxG]
      exact ENNReal.toReal_lt_of_lt_ofReal hxρ
    have hev : ∀ᶠ z : ℝ × M in 𝓝 (t, x), ρ z.1 z.2 < ρ₁ :=
      hjoint.continuousAt.eventually (isOpen_Iio.mem_nhds hρlt)
    have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝[{p | p.1 ∈ Icc a b}] (t, x)) (𝓝 x) :=
      continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [hsnd.eventually hupper, nhdsWithin_le_nhds hev, self_mem_nhdsWithin]
      with p hp hlt hpI
    have hGp : riemannianEDistOf (G p.1) O p.2 ≤ ENNReal.ofReal (ρ p.1 p.2) := hp p.1
    have hGlt : riemannianEDistOf (G p.1) O p.2 < ENNReal.ofReal ρ₁ :=
      hGp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ₁).mpr hlt)
    rw [hdeq p.1 hpI p.2 (Or.inr hGlt)]
    exact hGp

end RicciFlow.Geometry.LocalBarrier
