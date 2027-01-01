/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CurveSpeedBound
import RicciFlow.Geometry.Metric.WassersteinTwo
import DifferentialGeometry.Topology.Manifold.Diffeomorph.InverseFamily

/-! The graph coupling of a smooth velocity flow gives the sharp local
upper estimate for quadratic transport speed. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For every positive error, nearby graph-coupling costs are bounded by
the squared time gap times the actual initial velocity energy plus that error. -/
theorem eventually_riemannianWassersteinTwo_flow_sq_le_energy
    (g : SmoothRiemannianMetric I M) (μ : ProbabilityMeasure M)
    (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M)) (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)))
    {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2) (U ×ˢ univ))
    (hflow : ∀ r ∈ U, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X r (Φ r x))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hinit : ∀ x, Φ t₀ x = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, (riemannianWassersteinTwo g μ (μ.map (Φ t))).toReal ^ 2 ≤
      (t - t₀) ^ 2 * ((∫ x, g.inner x (X t₀ x) (X t₀ x) ∂(μ : Measure M)) + ε) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let S (p : ℝ × M) := g.inner (Φ p.1 p.2)
    (X p.1 (Φ p.1 p.2)) (X p.1 (Φ p.1 p.2))
  have hV : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E (Φ p.1 p.2) (X p.1 (Φ p.1 p.2)) : TangentBundle I M))
      (U ×ˢ univ) :=
    hX.continuous.comp_continuousOn (continuousOn_fst.prodMk hΦ.continuousOn)
  have hS : ContinuousOn S (U ×ˢ univ) := by
    have hc : ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (Φ p.1 p.2) (S p)) (U ×ˢ univ) :=
      (g.contMDiff.continuous.comp_continuousOn hΦ.continuousOn).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) hV hV
    intro p hp
    have hh := hc p hp
    rw [FiberBundle.continuousWithinAt_totalSpace] at hh
    exact hh.2
  have hS₀ : Continuous (fun x => S (t₀, x)) := by
    rw [← continuousOn_univ]
    exact hS.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨ht₀, mem_univ x⟩)
  have hSinit (x : M) : S (t₀, x) = g.inner x (X t₀ x) (X t₀ x) := by
    dsimp only [S]
    rw [hinit]
  have hclose : ∀ᶠ r in 𝓝 t₀, ∀ x : M, S (r, x) < S (t₀, x) + ε := by
    have hh := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := t₀) (P := fun r x => S (r, x) < S (t₀, x) + ε) (fun x _ =>
        (hS.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x⟩)).eventually_lt
          ((hS₀.comp continuous_snd).continuousAt.add_const ε) (by linarith))
    exact hh.mono (fun r hr x => hr x (mem_univ x))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds ht₀) hclose)
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  have hsub : uIcc t₀ t ⊆ {r | r ∈ U ∧ ∀ x : M, S (r, x) < S (t₀, x) + ε} :=
    ((convex_ball t₀ δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) ht).trans hδsub
  have hd (x : M) : (riemannianEDistOf g x (Φ t x)).toReal ^ 2 ≤
      (t - t₀) ^ 2 * (S (t₀, x) + ε) := by
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun r => Φ r x) (uIcc t₀ t) := by
      intro r hr
      exact (((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
        ⟨(hsub hr).1, mem_univ x⟩)).comp r
          (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by simp)).contMDiffWithinAt
    have hb (r : ℝ) (hr : r ∈ uIcc t₀ t) : g.inner (Φ r x)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s x) r (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s x) r (1 : ℝ)) ≤ S (t₀, x) + ε := by
      have hv : mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s x) r (1 : ℝ) = X r (Φ r x) := by
        rw [(hflow r (hsub hr).1 x).mfderiv]
        change (1 : ℝ) • X r (Φ r x) = _
        exact one_smul _ _
      rw [hv]
      exact ((hsub hr).2 x).le
    have hh := riemannianEDistOf_sq_le_of_speed_bound g hc hb
    rwa [hinit x] at hh
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v (μ : Measure M) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdisp : Continuous (fun x => (riemannianEDistOf g x (Φ t x)).toReal ^ 2) := by
    change Continuous (fun x => (edist x (Φ t x)).toReal ^ 2)
    have hc : Continuous (fun x => dist x (Φ t x) ^ 2) :=
      (continuous_id.dist (Φ t).contMDiff.continuous).pow 2
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hc
  have hrhs : Integrable (fun x => (t - t₀) ^ 2 * (S (t₀, x) + ε)) (μ : Measure M) :=
    hi (continuous_const.mul (hS₀.add_const ε))
  calc
    _ ≤ ∫ x, (riemannianEDistOf g x (Φ t x)).toReal ^ 2 ∂(μ : Measure M) :=
      riemannianWassersteinTwo_map_toReal_sq_le g μ (Φ t) (Φ t).contMDiff.continuous.measurable
    _ ≤ ∫ x, (t - t₀) ^ 2 * (S (t₀, x) + ε) ∂(μ : Measure M) :=
      integral_mono (hi hdisp) hrhs hd
    _ = _ := by
      rw [integral_const_mul, integral_add (hi hS₀) (integrable_const ε), integral_const]
      simp only [probReal_univ, one_smul, hSinit]

end RicciFlow.Geometry
