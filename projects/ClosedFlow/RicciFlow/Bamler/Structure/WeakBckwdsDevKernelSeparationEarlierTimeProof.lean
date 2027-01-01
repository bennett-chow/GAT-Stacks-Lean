/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationSlabPassageProof
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Analysis.Heat.Evolving.ConjugateMeanReproduction

/-! # (P2): a row separation failure moves to an earlier time (job J627)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7244–7277.

Target: (P2) `WeakBckwdsDevKernelSeparationEarlierTimeStatement`
(`WeakBckwdsDevKernelSeparationSlabPassageProof.lean`).

**Argument.** On a row with regular kernel slab `[a, T]`, fix `a ≤ s' < s₀ ≤ T` and a
`1`-Lipschitz `h` for `d_{s'}`. The re-pointed mean `u(z) = ∫ h dν_{z, s₀; s'}` is `1`-Lipschitz
for `d_{s₀}`: the easy direction of Kantorovich–Rubinstein bounds `u(z) - u(w)` by
`d_{W₁}^{s'}(ν_{z, s₀; s'}, ν_{w, s₀; s'})`, which is at most `d_{s₀}(z, w)` by `W₁` monotonicity
under the Ricci flow (`IsEvolvingHeatKernel.conjugateKernelDistance_mono`). The reproduction
formula (`IsEvolvingHeatKernel.continuous_and_integral_conjugate_mean`) gives
`∫ u dν_{p, t; s₀} = ∫ h dν_{p, t; s'}` for `s₀ ≤ t ≤ T`. So a bad inequality at `s₀`, tested
on `u`, is the failure at `s'` tested on `h`. Along the rows, eventually `D ≥ 132` and
`s₀ₖ - Tₖ > s`, so `s' = Tₖ + s` lies in `[kernelStart, s₀ₖ)`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
any spine box, or `d_s|ℛ = d_g`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Row-level heat flow of a `1`-Lipschitz test -/

/-- **Re-pointed means of a `1`-Lipschitz test are `1`-Lipschitz at the later time.** On a row
whose kernel slab is regular, for `kernelStart ≤ s' ≤ s₀ ≤ T` and `h` `1`-Lipschitz for
`d_{s'}`, the map `z ↦ ∫ h dν_{z, s₀; s'}` is `1`-Lipschitz for `d_{s₀}` (Kantorovich–Rubinstein,
easy direction, and `W₁` monotonicity under Ricci flow). -/
theorem weakBckwdsDev_repointedMean_lip (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s' s₀ : ℝ}
    (has : X.kernelStart ≤ s') (hss : s' ≤ s₀) (hsT : s₀ ≤ X.time) (h : X.data.M → ℝ)
    (hh : ∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s' a b) (z w : X.data.M) :
    |(∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s')) -
        ∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ w s')| ≤
      weakBckwdsDevDist X s₀ z w := by
  let g := X.data.S.base.metric
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hSR : ∀ v ∈ Ioo s' s₀, ∀ (q : X.data.M) (V : TangentSpace 𝓘(ℝ, E) q),
      -2 * ricciTensor (g v) q V V ≤ deriv (fun r => (g r).inner q V V) v := by
    intro v hv q V
    have hd := (metricDerivAt X.data.S X.data.isSolution
      ⟨v, hreg' ⟨has.trans_lt hv.1, hv.2.trans_le hsT⟩⟩ q V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd.symm.le
  have hed : ∀ a b, edist (h a) (h b) ≤ riemannianEDistOf (g s') a b := by
    intro a b
    rw [edist_dist, Real.dist_eq]
    calc ENNReal.ofReal |h a - h b| ≤ ENNReal.ofReal (riemannianEDistOf (g s') a b).toReal :=
          ENNReal.ofReal_le_ofReal (hh a b)
      _ = riemannianEDistOf (g s') a b := ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)
  let μ : X.data.M → ProbabilityMeasure X.data.M := fun z =>
    conjugateKernelProbability g X.kernel X.isKernel has hss hsT z
  have hmono : (riemannianWassersteinOne (g s') (μ z) (μ w)).toReal ≤
      weakBckwdsDevDist X s₀ z w := by
    have hm := X.isKernel.conjugateKernelDistance_mono hg has hss le_rfl hsT le_rfl hsT hSR z w
    rw [conjugateKernelDistance_same_time] at hm
    exact hm
  have hKR : ∀ a b, (∫ v, h v ∂(μ a : Measure X.data.M)) - ∫ v, h v ∂(μ b : Measure X.data.M) ≤
      (riemannianWassersteinOne (g s') (μ a) (μ b)).toReal := by
    intro a b
    have hle := (riemannianWassersteinOne_le_iff_lipschitz (g s') (μ a) (μ b) _).1 le_rfl h hed
    exact (ENNReal.ofReal_le_iff_le_toReal (riemannianWassersteinOne_ne_top _ _ _)).1 hle
  have h1 := hKR z w
  have h2 := hKR w z
  rw [riemannianWassersteinOne_comm (g s') (μ w) (μ z)] at h2
  exact abs_sub_le_iff.2 ⟨h1.trans hmono, h2.trans hmono⟩

/-- **A row failure at `s₀` gives a failure at every earlier slab time.** On a row whose
kernel slab is regular, for `kernelStart ≤ s' < s₀ ≤ t ≤ T`: if every `1`-Lipschitz test for
`d_{s₀}` satisfies the bad inequality at `(q, t; s₀)`, then the separation fails at `s'`. -/
theorem weakBckwdsDevKernelSeparationFailsAt_of_later (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {t B s' s₀ : ℝ} {q : X.data.M}
    (has : X.kernelStart ≤ s') (hss : s' < s₀) (hst : s₀ ≤ t) (htT : t ≤ X.time)
    (hbad : ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s₀ a b) →
      (∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) -
          ∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
            X.data.basepoint s₀) < weakBckwdsDevBaseMoment X t q - B) :
    WeakBckwdsDevKernelSeparationFailsAt X t B s' q := by
  intro h hh
  have hcont : Continuous h := by
    let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s').toPseudoMetricSpace
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hh a b
  have hu := hbad _ (weakBckwdsDev_repointedMean_lip X hreg has hss.le (hst.trans htT) h hh)
  rw [(X.isKernel.continuous_and_integral_conjugate_mean has hss hst htT h hcont q).2,
    (X.isKernel.continuous_and_integral_conjugate_mean has hss (hst.trans htT) le_rfl h hcont
      X.data.basepoint).2] at hu
  exact hu

/-! ## (P2) -/

/-- **(P2) `WeakBckwdsDevKernelSeparationEarlierTimeStatement`.** Eventually `D_{σ k} ≥ 132`
(`window_tendsto`) and `s₀ₖ - Tₖ > s` (`s < s∞`), so `Tₖ + s ∈ [kernelStart, s₀ₖ)`; the bad
inequality at `s₀ₖ` then gives the failure at `Tₖ + s`. -/
theorem weakBckwdsDevKernelSeparationEarlierTime :
    WeakBckwdsDevKernelSeparationEarlierTimeStatement.{u} E := by
  intro n Y X D ε y U ψ hrows t ht Cy B A₀ D' σ hσ s₀ q hq sinf s hs₀ hs hs132
  filter_upwards [(hrows.window_tendsto.comp hσ).eventually_ge_atTop 132,
    hs₀.eventually (lt_mem_nhds hs)] with k hD hlt
  obtain ⟨⟨-, hst⟩, -, -, -, hbad⟩ := hq k
  have hstart := hrows.kernel_start (σ k)
  have htT := (ht (σ k)).1
  change 132 ≤ D (σ k) at hD
  exact weakBckwdsDevKernelSeparationFailsAt_of_later (X (σ k)) (hrows.regular (σ k))
    (by linarith) (by linarith) hst (by linarith) hbad

end RicciFlow.Bamler.Structure
