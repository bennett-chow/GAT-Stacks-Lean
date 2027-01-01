/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateGeneralMixture

/-!
# Claim 9.24.1(c) for general conjugate flows

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252; proof l.6257–6262, the limit argument). Lane B4c-G, step (v) of scout S-924C's
plan (§1.2, risks R5, R7), refining S-924B §2 "B4". `ParabolicStage.exists_conjugate_extension`
(B4c.5, **C given** its hypotheses): B4c.3 for an arbitrary conjugate flow `μ̃` on `X^∞` before
`t* > t(x∞) + b'` with a nonnegative chart density `ṽ`. The helpers are **P**. No K. V-9 (Claims
2, 4(e), 4(f)): `ṽ` is read before `t*`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter MetricFlow.Correspondence

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **A regular chart through a point of `R*`** (Theorem 9.24, Claim 9.24.1(c), TeX l.6259–6260;
S-924C step (v) on S-924B's B4 plan): a point of `R*` of a subsequence below a time of `I^∞` is
`ψ(p, t)`, `t` interior, for a member `ψ` of Theorem 9.21's atlas (`thm921_atlas_of_setting`,
`ConvergenceChart.mem_interior_times`). V-9 (Claim 2): below a later time of `I^∞`. -/
private theorem exists_regularChart_of_mem_smoothSet {H : ℝ≥0} (hS : Setting P C J H) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {z : (P none).flow.SpaceTime}
    (hz : z ∈ smoothSet (P := fun o => P (o.map κ)) (C.reindex (Option.map κ)) J
      (fun o => hI (o.map κ)) (fun o => hIn (o.map κ)) (fun o => hcompat (o.map κ)))
    {s : ℝ} (hs : s ∈ I none) (hzs : (z.time : ℝ) < s) :
    ∃ (ψ : (P none).flow.RegularChart) (p : ψ.Carrier) (t : ℝ) (ht : t ∈ interior ψ.times),
      ψ.toSpaceTime (p, ⟨t, interior_subset ht⟩) = z := by
  obtain ⟨ns, hns, ι, -, K, hcov, -⟩ := thm921_atlas_of_setting (hS.comp_strictMono hκ)
    (fun o => hI (o.map κ)) (fun o => hIn (o.map κ)) (fun o => hcompat (o.map κ)) id strictMono_id
  have hmem : z ∈ ⋃ α, range (K α).lim.toSpaceTime := by
    rw [hcov]
    exact ⟨hz, s, hs, hzs⟩
  obtain ⟨α, ⟨p, t⟩, rfl⟩ := mem_iUnion.1 hmem
  exact ⟨_, p, t, (K α).mem_interior_times ((hS.comp_strictMono hκ).comp_strictMono
    (strictMono_id.comp hns)) p t.2 (hS.fullyDefined none hs) hzs, rfl⟩

/-- **In dimension `0` the stage domain is a point** (Theorem 9.24, TeX l.6238–6242; S-924C risk
R7 on S-924B's B4 plan), for a stage built from a local flow limit, as in B4c.1's dimension-`0`
case. V-9: no correction bears on this step. -/
private theorem exists_eq_of_dim_eq_zero_of_isOfLocalFlowLimit
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit) :
    St.dim = 0 → ∃ q₀ : St.domain, ∀ q, q = q₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, m, -, -, -, -, -, -, -, -, -, -, -, -, -, -, y, -, L, -, -,
    rfl⟩ := hSt
  intro h0
  change m = 0 at h0
  subst h0
  have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
  exact ⟨⟨L.center, L.center_mem⟩, fun q => L.injective_domainMap 0 (congrArg Subtype.val
    (@Subsingleton.elim _ (subsingleton_connectedComponentOpen_of_subsingleton (I := 𝓡 0)
      (y (L.sub 0))) (L.chart 0 q.1) (L.chart 0 L.center)))⟩

/-- **A smooth limit of solutions of mass `≤ 1` on the stage** (Theorem 9.24, Claim 9.24.1(c),
TeX l.6262; S-924C step (v) on S-924B's B4 plan): G3 (`exists_conjugate_smooth_limit_of_fixed`)
for the limit flow on `(a, b') ⊆ [a, b]`; in dimension `0` the solutions are constant and bounded
by `vol⁻¹` (Bolzano–Weierstrass). V-9 (Claim 2): the window lies in the stage's interval. -/
private theorem exists_limit_of_isConjugateSolutionOn
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit) {b' : ℝ}
    (hab : a < b') (hb' : b' ≤ b) (w : ℕ → ℝ × St.domain → ℝ)
    (hw : ∀ j, St.IsConjugateSolutionOn a b' (w j))
    (hm : ∀ j, ∀ σ ∈ Ioo a b', ∫⁻ y, ENNReal.ofReal (w j (σ, y))
      ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' W ∧
      ∀ σ ∈ Ioo a b', ∀ y, Tendsto (fun j => w (φ j) (σ, y)) atTop (𝓝 (W (σ, y))) := by
  have := borelSpace_borelOf St.domain
  by_cases hd : St.dim = 0
  · obtain ⟨q₀, hq₀⟩ := exists_eq_of_dim_eq_zero_of_isOfLocalFlowLimit St hSt hd
    have hR : ∀ (g : SmoothRiemannianMetric (𝓡 St.dim) St.domain) x, metricScalarAt g x = 0 :=
      fun g => metricScalarAt_eq_zero_of_finrank_eq_zero g (finrank_euclideanSpace_fin.trans hd)
    obtain ⟨σ₀, hσ₀⟩ := nonempty_Ioo.2 hab
    have hder : ∀ j, ∀ σ ∈ Ioo a b', HasDerivAt (fun σ' => w j (σ', q₀)) 0 σ := fun j σ hσ => by
      have h := (hw j).2.2 σ hσ q₀
      rwa [show (fun z => w j (σ, z)) = fun _ => w j (σ, q₀) from funext fun z => by rw [hq₀ z],
        laplacian_const, hR, zero_mul, sub_zero, neg_zero] at h
    have hc : ∀ j, ∀ σ ∈ Ioo a b', w j (σ, q₀) = w j (σ₀, q₀) := fun j σ hσ =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun τ hτ => (hder j τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => (hder j τ hτ).deriv) hσ hσ₀
    have hpos : riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ₀) univ ≠ 0 :=
      have := riemannianVolumeMeasure_isOpenPosMeasure (St.limit σ₀)
      isOpen_univ.measure_ne_zero _ ⟨q₀, mem_univ _⟩
    have hb : ∀ j, w j (σ₀, q₀) ∈ Icc 0
        (riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ₀) univ)⁻¹.toReal :=
      fun j => ⟨(hw j).2.1 _ ⟨hσ₀, mem_univ _⟩, (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.inv_ne_top.2 hpos)).1 (ENNReal.le_inv_iff_mul_le.2 (by
          have h := hm j _ hσ₀
          rwa [show (fun y => ENNReal.ofReal (w j (σ₀, y))) = fun _ => ENNReal.ofReal (w j (σ₀, q₀))
            from funext fun y => by rw [hq₀ y], lintegral_const] at h))⟩
    obtain ⟨v₀, hv₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
    refine ⟨φ, hφ, fun _ => v₀, ⟨contMDiffOn_const, fun _ _ => hv₀.1, fun σ _ x => ?_⟩,
      fun σ hσ y => ?_⟩
    · simpa only [laplacian_const, hR, zero_mul, sub_zero, neg_zero] using hasDerivAt_const σ v₀
    · rw [hq₀ y]
      exact hlim.congr fun j => (hc (φ j) σ hσ).symm
  · have := NeZero.mk ((finrank_euclideanSpace_fin (𝕜 := ℝ)).trans_ne hd)
    obtain ⟨φ, v, hφ, hvs, hvl, hvpde, hv0⟩ := exists_conjugate_smooth_limit_of_fixed hab
      (St.isRicciFlowOn_limit.mono fun σ hσ => ⟨hσ.1.le, hσ.2.le.trans hb'⟩)
      (fun j σ y => w j (σ, y)) (M₀ := 1) (fun j => (hw j).1) (fun j => (hw j).2.2)
      (fun j σ hσ y => (hw j).2.1 _ ⟨hσ, mem_univ y⟩)
      fun j σ hσ => (hm j σ hσ).trans_eq ENNReal.ofReal_one.symm
    exact ⟨φ, hφ, fun z => v z.1 z.2, ⟨hvs, fun z hz => hv0 _ hz.1 _, hvpde⟩,
      fun σ hσ y => hvl.tendsto_at ⟨hσ, mem_univ y⟩⟩

/-- **B4c.5: Claim 9.24.1(c) for general conjugate flows** (Theorem 9.24, TeX l.6252, proof
l.6257–6262, "via a limit argument"; S-924C step (v), risks R5, R7, on S-924B's B4 plan, with the
lead's `IdentifiesWith`). Given base times `t_n → t(x∞)`, `b' ≤ b`, a time of `I^∞` after
`t(x∞) + b'` and a conjugate heat flow `μ̃` before `t* > t(x∞) + b'` with a nonnegative chart
density `ṽ`, a smooth `w ≥ 0` solves the conjugate heat equation of the limit flow on
`(a, b') × domain` and identifies with `ṽ`. Proof: B4c.4 for finite mixtures `m_j → μ̃_{T₀}`, a
stage limit, the identification on `X^∞`; `w = 0` if no point is matched. Label **C given** its
hypotheses (the `χ`-free form; V-9 Claims 2, 4(e), 4(f): `ṽ` is read before `t*`). -/
theorem ParabolicStage.exists_conjugate_extension {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    (xInf : (P none).flow.SpaceTime)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    {b' : ℝ} (hb' : b' ≤ b) (hguard : ∃ s ∈ I none, (xInf.time : ℝ) + b' < s)
    (tstar : ℝ) (htstar : (xInf.time : ℝ) + b' < tstar)
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio tstar ⊆ (P none).times)).ConjugateHeatFlow)
    (vt : (P none).flow.SpaceTime → ℝ) (hvt0 : ∀ z, 0 ≤ vt z)
    (hvt : IsChartDensityBefore (P none).flow tstar μ vt) :
    ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' w ∧ St.IdentifiesWith C J b' w vt := by
  classical
  obtain ⟨s, hsI, hbs⟩ := hguard
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = ((xInf.time : ℝ) + b' + min tstar s) / 2 := ⟨_, rfl⟩
  have h1 : (xInf.time : ℝ) + b' < T₀ := by linarith only [hT₀, lt_min htstar hbs]
  have h3 : T₀ < s := by linarith only [hT₀, lt_min htstar hbs, min_le_right tstar s]
  by_cases hT : a < b' ∧ T₀ ∈ (P none).times
  · have hIl : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := by
      rw [(P none).subset.antisymm (hS.fullyDefined none)]
      exact hS.leftOpen none
    have hT' : T₀ ∈ (P none).times ∩ Iio tstar :=
      ⟨hT.2, mem_Iio.2 (by linarith only [hT₀, lt_min htstar hbs, min_le_left tstar s])⟩
    let μT : ProbabilityMeasure ((P none).flow.Slice ⟨T₀, hT.2⟩) := μ.probability ⟨T₀, hT'⟩
    obtain ⟨sj, cj, m, hc1, hm, hlim⟩ := ProbabilityMeasure.exists_tendsto_finite_mixture μT
    choose w hw hwid hwm using fun j => St.exists_mixture_extension hS hSt xInf hbase hb' (sj j)
      (cj j) (hc1 j).le (fun x => (⟨⟨T₀, hT.2⟩, x⟩ : (P none).flow.SpaceTime)) fun _ _ => h1
    obtain ⟨φ, hφ, W, hW, hWl⟩ := exists_limit_of_isConjugateSolutionOn St hSt hT.1 hb' w hw hwm
    refine ⟨W, hW, fun σ hσ y z hz ys hys hconv => ?_⟩
    have hz' : (z.time : ℝ) = xInf.time + σ := by
      refine tendsto_nhds_unique ((pointConvergesWithin_iff _ _ _ J).1 hconv).1
        (((hbase.comp St.strictMono_sub.tendsto_atTop).add_const σ).congr fun k => ?_)
      change ((xs (St.sub k)).time : ℝ) + σ = ((ys k).time : ℝ)
      rw [hys k (St.times_mem k σ ⟨hσ.1.le, hσ.2.le.trans hb'⟩)]
      rfl
    obtain ⟨ψ, p, t, ht, rfl⟩ := exists_regularChart_of_mem_smoothSet (hI := hI) (hIn := hIn)
      (hcompat := hcompat) hS St.strictMono_sub hz hsI (by linarith only [hz', hσ.2, hbs])
    change t = _ at hz'
    obtain ⟨φ', hφ', hl⟩ := RegularChart.exists_tendsto_mixture_density (hI none) hIl μ vt hvt0
      hvt hT' (fun j => sj (φ j)) (fun j => cj (φ j)) (fun j => m (φ j)) (fun j => hm (φ j))
      (hlim.comp hφ.tendsto_atTop) ψ p ht (by linarith only [hz', hσ.2, h1])
    exact tendsto_nhds_unique ((hWl σ hσ y).comp hφ'.tendsto_atTop)
      (hl.congr fun j => (hwid _ σ hσ y _ hz ys hys hconv).symm)
  · refine ⟨fun _ => 0, ⟨contMDiffOn_const, fun _ _ => le_rfl, fun σ _ x => ?_⟩,
      fun σ hσ y z hz ys hys hconv => ?_⟩
    · simpa only [laplacian_const, mul_zero, sub_zero, neg_zero] using hasDerivAt_const σ (0 : ℝ)
    · have hz' : (z.time : ℝ) = xInf.time + σ := by
        refine tendsto_nhds_unique ((pointConvergesWithin_iff _ _ _ J).1 hconv).1
          (((hbase.comp St.strictMono_sub.tendsto_atTop).add_const σ).congr fun k => ?_)
        change ((xs (St.sub k)).time : ℝ) + σ = ((ys k).time : ℝ)
        rw [hys k (St.times_mem k σ ⟨hσ.1.le, hσ.2.le.trans hb'⟩)]
        rfl
      exact absurd ⟨hσ.1.trans hσ.2, (hI none).out z.time.2 (hS.fullyDefined none hsI)
        ⟨by linarith only [hz', hσ.2, h1], h3.le⟩⟩ hT

end Bamler.MetricFlow.SmoothConvergence
