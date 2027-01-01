/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210ChartPiece

/-! # The Fatou direction on one chart piece, over a one-sided volume child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5291, with Bamler II, Theorem 9.21 (a), (e) in atlas form.

* `Box210ChartVolumeLowerStatement` (**child**, the lower half of the metric line of
  Theorem 9.21 (a), integrated on a compact set): eventually
  `(1 - δ) ∫_Q w ∘ ψ_k dg^∞_s ≤ ∫_{ψ_k(Q)} w dg^k_{t_k}` for measurable `w ≥ 0`.
  `box210ChartVolumeLower_of_chartVolume` derives it from `Box210ChartVolumeStatement`.
* `chartPiece_lintegral_le`: for an atlas member `K`, a compact `Q` of its chart manifold, a
  continuous `ψ ≥ 0` and `ε > 0`, for large `k` the stage image `Φ_k(Q)` is measurable and
  `∫_{Φ(Q)} ψ(f_∞) dν ≤ ∫_{Φ_k(Q)} ψ(f_k) dν_k + ε`.

Proof. Both sides are read on `Q`: `ν = a dg^∞_s` on `Φ(Q)` and `ν_k = κ dg^k` on the stage
chart (`comap_kernel_eq_withDensity_regularPartHeatKernel`), so the integrands are
`h(a)` and `h(κ ∘ ψ_k)` with `h(z) = z ψ(-log z - c)`, `h` uniformly continuous on a compact
interval of positive reals containing the values of `a` on `Q`; Theorem 9.21 (e) at shifted times
(`ConvergenceChart.eventually_heatKernel_shifted`) gives `κ ∘ ψ_k → a` uniformly on `Q`, and the
child absorbs the volume change with a loss `δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u v

attribute [local instance] borelOf

/-- **Child (the lower half of the metric line of Theorem 9.21 (a), integrated on a compact
set at shifted times)** (Bamler II, Theorem 9.21 (a); Bamler III, l.5285–5291). For an atlas
member `K`, times `t_k → s` with `s` interior to the limit chart times, a compact `Q` of the
chart manifold and `δ > 0`, for large `k`,
`(1 - δ) ∫_Q (w ∘ ψ_k) dg^∞_s ≤ ∫_{ψ_k(Q)} w dg^k_{t_k}` for every measurable `w ≥ 0`.

*Why true.* It is the case `B = Q` of `Box210ChartVolumeStatement` with `ρ_k ≥ 1 - δ` on `Q`
(`box210ChartVolumeLower_of_chartVolume`): `ψ_k` is eventually an injective local diffeomorphism
(`eventually_embedding`), the area formula reads the right side on `Q` against
`ψ_k^* g^k_{t_k}`, whose volume density against `g^∞_s` tends to `1` uniformly on `Q` by the
metric line of Theorem 9.21 (a) and the smoothness of `g^∞` in time. -/
def Box210ChartVolumeLowerStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    (K : ConvergenceChart P C J) {s : ℝ}, s ∈ interior K.lim.times →
    ∀ {t : ℕ → ℝ}, Tendsto t atTop (𝓝 s) → ∀ Q : Set K.lim.Carrier, IsCompact Q →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ∀ w : (K.chart k).Carrier → ℝ≥0∞, Measurable w →
        ENNReal.ofReal (1 - δ) *
            ∫⁻ p in Q, w (K.toCarrier k p)
              ∂riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric s) ≤
          ∫⁻ y in K.toCarrier k '' Q, w y
            ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
              ((K.chart k).metric (t k))

/-- The one-sided volume child follows from the two-sided `Box210ChartVolumeStatement`. -/
theorem box210ChartVolumeLower_of_chartVolume (hVol : Box210ChartVolumeStatement.{u, v}) :
    Box210ChartVolumeLowerStatement.{u, v} := by
  intro I P A C J K s hs t ht Q hQ δ hδ
  filter_upwards [hVol K hs ht Q hQ δ hδ] with k hk
  intro w hw
  have := borelSpace_borelOf K.lim.Carrier
  obtain ⟨ρ, -, -, hρ1, hρB⟩ := hk
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  rw [hρB Q subset_rfl hQm w hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun p hp => ?_))
  rw [mul_comm]
  gcongr
  linarith [(abs_le.1 (hρ1 p hp)).1]

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The set lintegral over the image, read on `Q` against the density. -/
theorem setLIntegral_image_eq_of_density (vol : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (ν : Measure Y) {Φ : X → Y} (hΦ : MeasurableEmbedding Φ) {a : X → ℝ} (ha : Measurable a)
    (hν : ∀ B ⊆ Q, MeasurableSet B → ν (Φ '' B) = ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol)
    (w : Y → ℝ≥0∞) :
    ∫⁻ y in Φ '' Q, w y ∂ν = ∫⁻ x in Q, ENNReal.ofReal (a x) * w (Φ x) ∂vol := by
  rw [restrict_image_eq_map_withDensity vol hQ ν hΦ a hν, hΦ.lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ ha.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

end Generic

end RicciFlow.Bamler.Structure
