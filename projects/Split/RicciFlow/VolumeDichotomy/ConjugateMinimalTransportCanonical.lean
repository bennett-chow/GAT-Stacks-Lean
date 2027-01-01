/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportFundamental
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import RicciFlow.VolumeDichotomy.ConjugateMinimalMetricUnit

/-! # The affine pullback is the original canonical pole rescaling -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- The metric in the generic naturality theorem is exactly the original
Q,h pole metric throughout the strict past of the pole. -/
theorem conjugateAffinePullbackMetric_canonical
    (hn : normalizedGradientRicciSoliton g f) {Q h s : ℝ}
    (hQ : 0 < Q) (hh : h < Q) (hs : s < h) :
    conjugateAffinePullbackMetric (localSignScaledMetric hn 1 zero_lt_one)
      (Q - h) (sub_pos.mpr hh) h (canonicalPoleDiffeomorph hn (h / Q)) s =
        localSignScaledMetric hn Q hQ s := by
  rw [scalarBlowupMetric_rebase_at_pole hn hQ hh (hs.trans hh)]
  unfold conjugateAffinePullbackMetric
  rw [localSignScaledMetric_unit_eq]
  rfl

omit [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- Instantaneous metric agreement in the strict past preserves all
fundamental-density clauses, including the left terminal trace. -/
theorem IsConjugateFundamentalDensity.congr_metric_past
    {G G' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (he : ∀ t < h, G t = G' t) : IsConjugateFundamentalDensity G' l h p k := by
  refine ⟨H.smooth,H.positive,?_,?_⟩
  · intro t ht x
    rw [← he t ht.2]
    exact H.backward t ht x
  · intro ψ hψ hc
    apply (H.trace ψ hψ hc).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [he t ht]

/-- Every single base strict-past density supplies a genuine fundamental
density on every original Q,h rescaled interval. -/
theorem canonical_past_density_transport_fundamental
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q l h : ℝ} (hQ : 0 < Q) (hlh : l < h) (hh : h < Q) (p : M)
    (k : ℝ → M → ℝ)
    (hfund : ∀ b < 0, IsConjugateFundamentalDensity (localSignScaledMetric hn 1 zero_lt_one)
      b 0 (canonicalPoleDiffeomorph hn (h / Q) p) k) :
    IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p
      (conjugateAffinePullbackDensity k (Q - h) h (canonicalPoleDiffeomorph hn (h / Q))) := by
  let a := Q-h
  have ha : 0 < a := sub_pos.mpr hh
  let b := (l-h)/a
  have hb : b < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlh) ha
  have H := (hfund b hb).affine_pullback hdim hb ha h (canonicalPoleDiffeomorph hn (h / Q))
  have he : a*b+h = l := by
    dsimp [b]
    field_simp [ha.ne']; ring
  rw [he] at H
  simpa only [Diffeomorph.symm_apply_apply] using H.congr_metric_past
    (fun t ht => conjugateAffinePullbackMetric_canonical hn hQ hh ht)

end RicciFlow.VolumeDichotomy
