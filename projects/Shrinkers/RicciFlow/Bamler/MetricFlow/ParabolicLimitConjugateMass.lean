/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateStage
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitDensityIdentity
import RicciFlow.Geometry.Measure.LocalPullbackMass

/-!
# The mass bound for conjugate limits on the parabolic stage

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252; proof l.6257–6262). Lane B4c-G, step B4c.1m of scout S-924C's plan (§1.2 (v),
risk R4), refining S-924B §2 "B4". `ParabolicStage.lintegral_le_one_of_cInfLocConvergesOn`: a
`C^∞_loc` limit of stage read-outs of conjugate heat flows has slice masses `≤ 1`. Proof: B4c.0c
bounds the chart masses, `lintegral_localPullMetric_le` transfers them to the pulled-back metrics,
`tendsto_lintegral_withDensity_of_metricCPConvergenceOn` passes to the limit on compacts (Urysohn
functions), and `compactCovering` exhausts the domain (risk R4). Label **P** from its hypotheses;
no C, no K. V-9 (Claims 2, 4(f)): the windows end before the terminal times.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **B4c.1m: the conjugate limit on the stage has mass at most `1`** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6262, the limit argument for general conjugate heat flows, which needs the
slice masses of the limits of the mixture extensions; S-924C step B4c.1m, risk R4, on S-924B's B4
plan). For conjugate heat flows `μ^n` before `T n` with nonnegative chart densities `v^n`, if
eventually `t_{sub k} + b' ≤ T (sub k)` and the read-outs `v^{sub φ k} ∘ ψ′_{φ k}` converge in
`C^∞_loc` on `(a, b') × domain` to `w`, then `∫ w(σ, ·) dvol(g′_σ) ≤ 1` for every `σ ∈ (a, b')`:
the masses `≤ 1` of the chart densities pass to the vague limit on compacts, then to the whole
domain by a compact exhaustion. V-9 (Claims 2, 4(f)): the windows end before the terminal times. -/
theorem ParabolicStage.lintegral_le_one_of_cInfLocConvergesOn
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {b' : ℝ} (hb' : b' ≤ b) (T : Option ℕ → ℝ)
    (hT : ∀ᶠ k in atTop, ((xs (St.sub k)).time : ℝ) + b' ≤ T (some (St.sub k)))
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (v : ∀ o, (P o).flow.SpaceTime → ℝ) (hv0 : ∀ o z, 0 ≤ v o z)
    (hv : ∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ × St.domain → ℝ}
    (hw : CInfLocConvergesOn (n := St.dim) (Ioo a b' ×ˢ univ)
      (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k)) (v (some (St.sub (φ k))))
        (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) w) :
    ∀ σ ∈ Ioo a b', ∫⁻ x, ENNReal.ofReal (w (σ, x))
      ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) ≤ 1 := by
  intro σ hσ
  have := borelSpace_borelOf St.domain
  have : LocallyCompactSpace St.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 St.dim)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hT)
  have hsh : StrictMono (· + N : ℕ → ℕ) := fun _ _ h => Nat.add_lt_add_right h N
  have hsub : ∀ k, Ioo (((xs (St.sub k)).time : ℝ) + a) ((xs (St.sub k)).time + b) ⊆
      (St.chart k).times := fun k s hs => by
    convert St.times_mem k (s - (xs (St.sub k)).time) ⟨by linarith only [hs.1],
      by linarith only [hs.2]⟩ using 1
    ring
  have hwin : ∀ k, ∀ s ∈ Ioo (((xs (St.sub k)).time : ℝ) + a) ((xs (St.sub k)).time + b'),
      s ∈ (St.chart k).openTimes := fun k s hs => by
    have h2 : s < (xs (St.sub k)).time + b := by linarith only [hs.2, hb']
    exact ⟨hsub k ⟨hs.1, h2⟩,
      mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hs.1 h2) (hsub k))⟩
  have hs : ∀ k, ((xs (St.sub (φ (k + N)))).time : ℝ) + σ ∈ (St.chart (φ (k + N))).openTimes :=
    fun k => hwin _ _ ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have hsT : ∀ k, ((xs (St.sub (φ (k + N)))).time : ℝ) + σ < T (some (St.sub (φ (k + N)))) :=
    fun k => by linarith only [hσ.2, hN (k + N) (Nat.le_add_left N k)]
  set g : ℕ → SmoothRiemannianMetric (𝓡 St.dim) St.domain := fun k =>
    localPullMetric ((St.chart (φ (k + N))).metric (((xs (St.sub (φ (k + N)))).time : ℝ) + σ))
      (St.toCarrier (φ (k + N))) (St.isLocalDiffeomorph (φ (k + N))) with hg
  set rd : ℕ → St.domain → ℝ := fun k y => pullFun (St.chart (φ (k + N)))
    (St.toCarrier (φ (k + N))) (v (some (St.sub (φ (k + N)))))
    (((xs (St.sub (φ (k + N)))).time : ℝ) + σ, y) with hrd
  have hrc : ∀ k, Continuous (rd k) := fun k => by
    refine ((hv _ _ _ (hs k) (hsT k)).1.comp
      (IsLocalDiffeomorph.contMDiff (St.isLocalDiffeomorph _)).continuous).congr fun y => ?_
    simp only [hrd, pullFun, Function.comp_apply]
    rw [dite_eq_left (hs k).1]
  have hmass : ∀ k, ∫⁻ y, ENNReal.ofReal (rd k y)
      ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (g k) ≤ 1 := fun k =>
    (RicciFlow.Geometry.Measure.lintegral_localPullMetric_le _ _ (St.isLocalDiffeomorph (φ (k + N)))
      (St.injective (φ (k + N))) fun p => ENNReal.ofReal (pullFun (St.chart (φ (k + N))) id
        (v (some (St.sub (φ (k + N))))) (((xs (St.sub (φ (k + N)))).time : ℝ) + σ, p))).trans
      (((ParabolicStage.pullFun_spec_of_isChartDensityBefore (hI _) (μ _) (v _) (hv0 _) (hv _)
        (St.chart (φ (k + N))) (hwin _) (hN (k + N) (Nat.le_add_left N k)) _
        fun _ => rfl).2.2 σ hσ).trans_eq ENNReal.ofReal_one)
  have hlim : TendstoLocallyUniformly rd (fun y => w (σ, y)) atTop :=
    tendstoLocallyUniformlyOn_univ.1 ((hw.comp_strictMono hsh).1.comp (fun y => (σ, y))
      (fun y _ => ⟨hσ, mem_univ y⟩) (continuous_const.prodMk continuous_id).continuousOn)
  have hmetric : ∀ K : Set St.domain, IsCompact K →
      MetricCPConvergenceOn K 0 g (St.limit σ) (St.limit σ) := fun K hK ε hε => by
    obtain ⟨k₀, hk₀⟩ :=
      eventually_atTop.1 ((hφ.comp hsh).tendsto_atTop.eventually (St.metric_tendsto K hK 0 ε hε))
    exact ⟨k₀, fun k hk => hk₀ k hk σ ⟨hσ.1.le, hσ.2.le.trans hb'⟩⟩
  set ν := (riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ)).withDensity
    fun y => ENNReal.ofReal (w (σ, y)) with hν
  have hK : ∀ K : Set St.domain, IsCompact K → ν K ≤ 1 := fun K hK => by
    obtain ⟨f, hf1, -, hfc, hf01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    have hl := tendsto_lintegral_withDensity_of_metricCPConvergenceOn hmetric hrc hlim f.continuous
      hfc
    calc ν K = ∫⁻ x in K, ENNReal.ofReal (f x) ∂ν := by
          rw [setLIntegral_congr_fun hK.measurableSet fun x hx => by
            rw [hf1 hx, Pi.one_apply, ENNReal.ofReal_one], setLIntegral_one]
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := setLIntegral_le_lintegral K _
      _ ≤ 1 := le_of_tendsto' hl fun k => by
          rw [lintegral_withDensity_eq_lintegral_mul _ (hrc k).measurable.ennreal_ofReal
            f.continuous.measurable.ennreal_ofReal]
          refine (lintegral_mono fun x => ?_).trans (hmass k)
          exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (hf01 x).2)
  have hU : ν univ ≤ 1 := by
    rw [← iUnion_compactCovering St.domain]
    exact le_of_tendsto' (tendsto_measure_iUnion_atTop fun _ _ h => compactCovering_subset _ h)
      fun n => hK _ (isCompact_compactCovering _ n)
  exact (setLIntegral_univ _).symm.trans_le ((withDensity_apply _ .univ).symm.trans_le hU)

end Bamler.MetricFlow.SmoothConvergence
