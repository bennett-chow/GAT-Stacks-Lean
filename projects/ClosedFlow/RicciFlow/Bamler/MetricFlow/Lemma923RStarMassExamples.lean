/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStarMass
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMass

/-!
# Examples for RS-C: the stage mass from the density bound

Consumers of `Lemma923RStarMass` (Bamler 2023, Lemma 9.23, the `r_*(α)` clause, arXiv v2
`synthflow31-arxiv-2.tex` l.5465–5476, and Claim 9.23.2, l.5540–5592; the `r_*(α)` lane,
checkpoint RS-C).

- `exists_measure_ball_ge_of_isHCenter_explicit`: the explicit reproduction step at `H`-centres
  gives back the existential `MetricFlowPair.exists_measure_ball_ge_of_isHCenter`, with
  `m = ¼ μ_T(B(x, ρ/2))` and `δ = ρ²/(16 (H + 1))`.
- `exists_pos_density_limit_forward_of_densityModulus`: the core
  `Realization.stageMass_of_densityModulus` is, verbatim, the input `hS4` of UC3's engine
  `Realization.exists_pos_density_limit_forward_of_stage`, with the radius `ρ` and the mass
  `stageMassConstOf n r αv a c₁`. So the forward time of UC3 becomes
  `forwardMassTime H ρb ρ (stageMassConstOf n r αv a c₁)`, a function of data fixed by `α`.

Labels: P. No C, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.RStarMassExamples

/-- **The explicit step gives back the existential one**: the conclusion of
`MetricFlowPair.exists_measure_ball_ge_of_isHCenter`, from
`MetricFlowPair.inv_four_mul_measure_ball_le_of_isHCenter` with `m = ¼ μ_T(B(x, ρ/2))` (positive
by full support) and `δ = ρ²/(16 (H + 1))`. -/
theorem exists_measure_ball_ge_of_isHCenter_explicit {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (H : ℝ≥0) (T : P.times) (x : P.flow.Slice T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (s : P.times) (hsT : s ≤ T), (T : ℝ) - s < δ →
      ∀ z : P.flow.Slice s, P.flow.IsHCenter H s T hsT x z →
        m ≤ (P.conjugate.probability s : Measure (P.flow.Slice s)) (Metric.ball z ρ) :=
  ⟨4⁻¹ * (P.conjugate.probability T : Measure (P.flow.Slice T)) (Metric.ball x (ρ / 2)),
    ENNReal.mul_pos (by norm_num) (P.conjugate_measure_ball_pos T x (half_pos hρ)).ne',
    ρ ^ 2 / (16 * ((H : ℝ) + 1)), by positivity,
    fun _ hsT hδ _ hz => P.inv_four_mul_measure_ball_le_of_isHCenter H hsT hz hρ hδ.le⟩

section Chart

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {H : ℝ≥0} {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **RS-C feeds UC3's engine** (`Realization.exists_pos_density_limit_forward_of_stage`): with
the stage controls `hspace`, `hdist` of UC6 and the densities `u` of the stage identity, the
core `Realization.stageMass_of_densityModulus` is the engine's mass input `hS4` at the radius `ρ`
with the mass `stageMassConstOf n r αv a c₁`. The radius constraints are those of the planned
assembly, `c₁ ≤ ρ/4` and `c₁ ≤ r/4` (the core needs only `c₁ ≤ ρ/2` and `c₁ < r/2`). So
`v(Δ, q) > 0` at a point `q` of `closure M' ∩ C(c)` for every
`Δ ∈ (0, forwardMassTime H ρb ρ (stageMassConstOf n r αv a c₁)]` with `t(x_∞) + Δ < hi`. -/
theorem exists_pos_density_limit_forward_of_densityModulus
    (hI : ∀ o, (P o).times.OrdConnected) (hC : D.IsChartRealization ψ hn yk) {αv : ℝ}
    (hαv : 0 < αv)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r αv)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes)
    {a : ℝ} (ha : 0 < a)
    (hdens : ∀ᶠ k in atTop, a ≤ nonterminalDensity (hI (some k)) (P (some k)).conjugate (xs k))
    {ρ c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁ρ : c₁ ≤ ρ / 4) (hc₁r : c₁ ≤ r / 4)
    (hU : ChartFlow.DensityModulus.{u} n hr αv a c₁)
    (u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).point r → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - ((xs (φ₀ (L.sub k))).time : ℝ)))).withDensity
          fun q => ENNReal.ofReal
            (L.pullbackFun u k (w - ((xs (φ₀ (L.sub k))).time : ℝ), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
      IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {ρb Λ : ℝ} (hΛ : 1 ≤ Λ) (hρΛ : 4 * Λ * ρ ≤ ρb) (hρb : ρb ≤ D.ρ₀)
    (hspace : ∀ᶠ k in atTop, ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - ((xs (φ₀ (L.sub k))).time : ℝ)))
          ⟨L.center, L.center_mem⟩ q < ENNReal.ofReal ρb → q ∈ D.space)
    (hdist : ∀ᶠ k in atTop, ∀ w₀ ∈ Ioo D.lo D.hi, ∀ w₁ ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w₁ - ((xs (φ₀ (L.sub k))).time : ℝ)))
          ⟨L.center, L.center_mem⟩ q ≤
        ENNReal.ofReal Λ * riemannianEDistOf (L.pullback k (w₀ - ((xs (φ₀ (L.sub k))).time : ℝ)))
          ⟨L.center, L.center_mem⟩ q)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H ρb ρ (stageMassConstOf n r αv a c₁))
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∃ q ∈ closure D.space ∩ connectedComponent (⟨L.center, L.center_mem⟩ : L.domain),
      0 < v (Δ, q.val) :=
  D.exists_pos_density_limit_forward_of_stage u hemb hν hφ hvc hvu (by linarith)
    (stageMassConstOf_pos n hr hαv ha hc₁) hΛ hρΛ hρb hspace hdist
    (D.stageMass_of_densityModulus hI hC hαv hb hwk hdens hc₁ (by linarith) (by linarith) hU)
    hΔ hΔf hΔw

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.RStarMassExamples

end
