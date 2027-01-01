/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityExamples
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationShrinkExamples
import RicciFlow.Bamler.MetricFlow.Lemma923MapExtension

/-!
# Examples for the mass input of the chart realization of Lemma 9.23

Consumers of `Lemma923MapMass` (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, Section 9.4, proof of Lemma 9.23, Claim 9.23.2 and the mass input of
Claim 9.23.3), with the conclusions used.

- **The witness, with no hypothesis beyond the setting.** The realization exported by
  `Witness.exists_chartRealization_massPos` has the limit maps of Claim 9.23.3
  (`Realization.exists_limitMap`) and the kernel extension of Claim 9.23.5(a)
  (`LimitMap.exists_kernelExtension`); it keeps the stage identity `hν` of the chart densities
  (`IsChartRealization.comap_slice_eq_withDensity`, fed by the exported chart windows `hwk`), and
  in nonzero dimension the exported bounds `hb` and chart windows `hwk`, in that order, feed the
  density positivity of the chart densities
  (`StageDensityExamples.exists_density_limit_pos_nhds_of_isChartRealization`).
- **An abstract consumer of the mass step.** Every realization with the hypotheses of
  `Realization.exists_shrink_restrict_massPos` has a shrunk and restricted realization with limit
  maps.
- **Dimension `0`.** The shape of the conclusion of the mass step, `MassPos` of a shrunk and
  restricted realization, holds for `pointRealization` shrunk to `(-1/4, 1/4)` and restricted
  along `k ↦ k + 1` (`Realization.massPos_of_dim_eq_zero`, the input of the `n = 0` branch of the
  `Witness` form). No realization of positive dimension is constructed (as for IC-72).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.MassExamples

/-! ### The witness -/

section Witness

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The limit maps of Claim 9.23.3 with no hypothesis beyond the setting**: in the setting of
Section 9.4, for a witness of smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, the
realization of `Witness.exists_chartRealization_massPos` has limit maps (CP-2's
`Realization.exists_limitMap`, whose hypothesis `MassPos` is exported). -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf w.point), Nonempty (LimitMap D) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    w.exists_chartRealization_massPos hS hlt
  exact ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp⟩

/-- **The kernel extension of Claim 9.23.5(a) with no hypothesis beyond the setting**: the limit
maps of the exported realization extend to all window times
(`LimitMap.exists_kernelExtension`). -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf w.point) (Φ : LimitMap D),
      ∃ Cs : ℝ, 0 < Cs ∧ Nonempty (KernelExtension Φ Cs) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    w.exists_chartRealization_massPos hS hlt
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  exact ⟨n, r, hr, _, _, L, D, Φ, Φ.exists_kernelExtension⟩

section Density

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The exported realization keeps the stage identity of the chart densities**: with the chart
windows `hwk` of the `Witness` form, the slice maps of the exported (shrunk and restricted)
realization pull the conjugate heat measures back to the chart densities `chartFlowDensity`
(IC-72's binder `hν`, from `IsChartRealization.comap_slice_eq_withDensity`), alongside
`MassPos`. -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (φ₀ : ℕ → ℕ)
      (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
      (yk : ∀ k, (ψ k).Carrier)
      (hwk : ∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
        (ψ k).openTimes)
      (L : ChartFlowLimit
        (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf w.point),
      D.MassPos ∧ ∀ k w' (hw' : w' ∈ Ioo D.lo D.hi),
        ((P (some (D.idx k))).conjugate.probability ⟨w', D.times_some k hw'⟩ :
            Measure _).comap (D.slice k hw') =
          (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
            (L.pullback k (w' - (fun k => ((w.point (φ₀ k)).time : ℝ)) (L.sub k)))).withDensity
            fun q => ENNReal.ofReal (L.pullbackFun
              (chartFlowDensity ψ hn yk (fun k => ((w.point (φ₀ k)).time : ℝ)) hwk) k
              (w' - (fun k => ((w.point (φ₀ k)).time : ℝ)) (L.sub k), q.val)) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    w.exists_chartRealization_massPos hS hlt
  exact ⟨n, r, hr, φ₀, ψ, hn, yk, hwk, L, D, hmp, hC.comap_slice_eq_withDensity hwk⟩

/-- **The exported bounds and chart windows feed the density positivity** (the hypothesis order
`hb`, `hwk` of L6b and L6c): in nonzero dimension, the chart densities of the exported
realization have a density limit `v` along some `φ`, positive on `[a, b] × closure O` for some
`a < 0 < b` and some open neighbourhood `O` of the centre
(`StageDensityExamples.exists_density_limit_pos_nhds_of_isChartRealization`). -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (φ₀ : ℕ → ℕ)
      (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
      (yk : ∀ k, (ψ k).Carrier)
      (hwk : ∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
        (ψ k).openTimes)
      (L : ChartFlowLimit
        (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf w.point),
      D.MassPos ∧ (n ≠ 0 → ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
        (∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
          IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun
            (chartFlowDensity ψ hn yk (fun k => ((w.point (φ₀ k)).time : ℝ)) hwk) (φ n))
            v atTop K) ∧
        ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∃ O : Set L.domain, IsOpen O ∧
          (⟨L.center, L.center_mem⟩ : L.domain) ∈ O ∧ ∀ σ ∈ Icc a b, ∀ q ∈ closure O,
            0 < v (σ, q.val)) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    w.exists_chartRealization_massPos hS hlt
  refine ⟨n, r, hr, φ₀, ψ, hn, yk, hwk, L, D, hmp, fun h0 => ?_⟩
  have : NeZero n := ⟨h0⟩
  exact StageDensityExamples.exists_density_limit_pos_nhds_of_isChartRealization hC hb hwk

end Density

end Witness

/-! ### An abstract consumer of the mass step -/

section Abstract

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The mass step gives limit maps**: under the hypotheses of
`Realization.exists_shrink_restrict_massPos` (the stage identity and the outputs of IC-72's
headline), a shrunk and restricted realization has the limit maps of Claim 9.23.3. -/
example (D : Realization P C J H L τ xInf xs) (u : ∀ i, ℝ → M i → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {O : Set L.domain} (hO : IsOpen O)
    (hcO : (⟨L.center, L.center_mem⟩ : L.domain) ∈ O)
    (hpos : ∀ σ ∈ Icc a b, ∀ q ∈ closure O, 0 < v (σ, q.val)) :
    ∃ (lo' hi' : ℝ) (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
      (space' : Set L.domain) (hopen : IsOpen space') (hsub : space' ⊆ D.space)
      (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space'),
      Nonempty (LimitMap ((D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).restrict φ hφ)) := by
  obtain ⟨lo', hi', hlo, hhi, hT, sp, hsp, hsub, hc, hmp⟩ :=
    D.exists_shrink_restrict_massPos u hemb hν hφ hvc hvu ha hb hO hcO hpos
  exact ⟨lo', hi', hlo, hhi, hT, sp, hsp, hsub, hc, Realization.exists_limitMap _ hmp⟩

end Abstract

/-! ### Dimension `0` -/

section Point

open Lemma923Map.Examples

/-- **The conclusion shape of the mass step in dimension `0`**: `pointRealization` shrunk to the
window `(-1/4, 1/4)` (`pointRealizationShrink`) and restricted along `k ↦ k + 1` satisfies
`MassPos` (`Realization.massPos_of_dim_eq_zero`; its charts `onePointChart` have dimension `0`).
-/
example : (pointRealizationShrink.restrict (· + 1) (strictMono_id.add_const 1)).MassPos :=
  Realization.massPos_of_dim_eq_zero _ fun _ => rfl

/-- **Its limit maps exist** (`Realization.exists_limitMap`). -/
example : Nonempty (LimitMap (pointRealizationShrink.restrict (· + 1)
    (strictMono_id.add_const 1))) :=
  Realization.exists_limitMap _ (Realization.massPos_of_dim_eq_zero _ fun _ => rfl)

end Point

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.MassExamples

end
