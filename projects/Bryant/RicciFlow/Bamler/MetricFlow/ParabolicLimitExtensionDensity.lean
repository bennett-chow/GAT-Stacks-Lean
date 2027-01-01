/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionBasic
import RicciFlow.Bamler.MetricFlow.ParabolicStagePredicate
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Analysis.Parabolic.LocalPositivity.VanishingTime
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterVolume

/-!
# Theorem 9.24, lane B6: positivity of the densities, the vanishing time, the dimension

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6232–6273. Lane B6
(with B6a), checkpoint B6-1: the density lemmas of the B6 plan (§1.4: 0a, 0d, T0, dim).

## Main results

- `nonterminalDensity_pos_of_mem_regularPart` (0a): the canonical density `v^∞` of the
  conjugate heat flow of a metric flow pair is positive at every regular point with an earlier
  and a later time. A zero at `φ(p, s)` spreads to `[s, d) × U`, `U` the component of `p`, by the
  strong maximum principle for the conjugate heat equation (`conjugateHeat_zero_on_of_zero`); at
  a later time `s′ ∈ (s, d)` the open set `φ_{s′}(U)` is then `μ_{s′}`-null, against the full
  support of the pair. This is the mechanism of L7F's `KernelExtension.pos_of_comap_eq_withDensity`
  and of F-912f's `RegularChart.exists_isOpen_kernel_image_eq_zero`, on regular charts of `X^∞`.
- `ParabolicStage.exists_vanishingTime` (0d): B5 (`conjugateHeat_exists_vanishingTime`) on a stage
  ball `(a, b) × B_{g′_0}(x′, r′)`, `r′ < r`: the time `T_s` with `v′ > 0` before and `v′ = 0`
  from `T_s` on (TeX l.6264–6265).
- `ParabolicStage.density_limit_pos_center` (T0): `v′(0, x′) > 0` if `x_∞ ∈ R*` of the
  subsequence `St.sub ∘ φ` (TeX l.6264: `T* > 0`). B3 on the own stage (R1, R2) gives
  `v′(0, x′) = v^∞(x_∞)`, and 0a.
- `ParabolicStage.dim_eq_of_pointConvergesWithin` (dim): every regular chart of `X^∞` through a
  within-limit `w ∈ R*` of stage points has the stage's dimension (the dimension argument of B3,
  through a member at `w`). It supplies `φ.dim = St.dim` to the SI bridge without changing B4ab.

## Deviations from the plan (B6 PLAN §1.4)

- 0a takes an earlier time of `𝔱(z)` in addition to the later one. At the initial time of the
  flow the library's strong maximum principle (stated on open time intervals) does not apply.
  Every consumer has an earlier time (the times of `I^∞` are left-open in `Setting`).
- T0 takes `x_∞ ∈ R*(St.sub ∘ φ)` (`hR`) in place of `hP`. The plan derives `hR` from `hP` by
  B6.W1 at the centre, which is in checkpoint B6-2; with W1 this is one application.

## Labels

Every declaration is **P**. No D, no C, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-! ## 0a: the canonical density is positive on the regular part -/

/-- **B6.0a: the canonical density is positive at regular points with an earlier and a later
time** (TeX l.6264; the positivity of `v^∞` used for `T* > 0` and for (a)). Let `P₀` be a metric
flow pair over an interval and `z` a regular point with times of `P₀` before and after `𝔱(z)`.
Then `v^∞(z) > 0`, for `v^∞` the canonical density `nonterminalDensity` of the pair's conjugate
heat flow. In a regular chart `φ` with `z = φ(p, s)`, the density solves the conjugate heat
equation on `(c, d) ∋ s`; a zero at `(s, p)` spreads to `[s, d) × U`, `U` the component of `p`
(`conjugateHeat_zero_on_of_zero`). At `s′ ∈ (s, d)`, a left-accumulation time, `φ_{s′}(U)` is
open and `μ_{s′}`-null, which contradicts the full support of the pair (`fullSupport`). -/
theorem nonterminalDensity_pos_of_mem_regularPart {I₀ : Set ℝ} (P₀ : MetricFlowPair.{u} I₀)
    (hI₀ : P₀.times.OrdConnected) {z : P₀.flow.SpaceTime} (hz : z ∈ P₀.flow.regularPart)
    (hearlier : ∃ s ∈ P₀.times, s < (z.time : ℝ))
    (hlater : ∃ s ∈ P₀.times, (z.time : ℝ) < s) :
    0 < nonterminalDensity hI₀ P₀.conjugate z := by
  obtain ⟨φ, hφ, ⟨p, s⟩, rfl⟩ := hz
  obtain ⟨s₀, hs₀, hs₀s⟩ := hearlier
  obtain ⟨s₁, hs₁, hss₁⟩ := hlater
  replace hφ : φ.times ∈ 𝓝[P₀.times] (s : ℝ) := hφ
  replace hs₀s : s₀ < (s : ℝ) := hs₀s
  replace hss₁ : (s : ℝ) < s₁ := hss₁
  have hJI : nonterminalTimes P₀.times ⊆ P₀.times := nonterminalTimes_subset
  have hJc := ordConnected_nonterminalTimes hI₀
  set μ := P₀.conjugate.restrict P₀.flow hJI
  have hsI : (s : ℝ) ∈ P₀.times := φ.times_subset s.2
  have hsJ : (s : ℝ) ∈ nonterminalTimes P₀.times := ⟨hsI, s₁, hs₁, hss₁⟩
  have hs : (s : ℝ) ∈ φ.openTimes := ⟨s.2, hφ⟩
  -- chart times `c < s < d < r`, all non-terminal
  obtain ⟨c, hcI, hcφ, hcs⟩ := exists_lt_mem_of_mem_nhdsWithin hI₀ hφ subset_rfl hsI hs₀ hs₀s
  obtain ⟨r₀, hr₀J, hsr₀⟩ := exists_gt_mem_nonterminalTimes hI₀ s hsJ
  obtain ⟨r, hrJ, hrφ, hsr⟩ := exists_gt_mem_of_mem_nhdsWithin hJc hφ hJI hsJ hr₀J hsr₀
  have hsd : (s : ℝ) < ((s : ℝ) + r) / 2 := by linarith
  have hdr : ((s : ℝ) + r) / 2 < r := by linarith
  have hdφ : ((s : ℝ) + r) / 2 ∈ φ.times := φ.ordConnected_times.out s.2 hrφ ⟨hsd.le, hdr.le⟩
  have hdJ : ((s : ℝ) + r) / 2 ∈ nonterminalTimes P₀.times := hJc.out hsJ hrJ ⟨hsd.le, hdr.le⟩
  have hcJ : c ∈ nonterminalTimes P₀.times := ⟨hcI, s, hsI, hcs⟩
  have hcd : c < ((s : ℝ) + r) / 2 := hcs.trans hsd
  have hIcc : Icc c (((s : ℝ) + r) / 2) ⊆ φ.times := fun t ht => φ.ordConnected_times.out hcφ hdφ ht
  have hJcc : Icc c (((s : ℝ) + r) / 2) ⊆ nonterminalTimes P₀.times := fun t ht =>
    hJc.out hcJ hdJ ht
  -- the chart density solves the conjugate heat equation on `(c, d)`
  have hRF := φ.isRicciFlowOn.mono hIcc
  have hv := φ.isConjugateHeatOn_chartConjugateDensity hJI hJc μ hcJ hcφ hdJ hdφ
    ⟨r, hrJ, hrφ, hdr⟩ hcd.le
  rw [hRF.isConjugateHeatOn_iff Ioo_subset_Icc_self] at hv
  obtain ⟨hjs, -, -, hpde⟩ := hv
  have hg := (φ.isRicciFlowOn.mono (Ioo_subset_Icc_self.trans hIcc)).contMDiffOn_of_isOpen
    isOpen_Ioo
  have hR : ContinuousOn (fun q : ℝ × φ.Carrier => metricScalarAt (φ.metric q.1) q.2)
      (Ioo c (((s : ℝ) + r) / 2) ×ˢ connectedComponent p) :=
    (hRF.isSolutionOn_closed hcd subset_rfl).scalarCont.mono
      (prod_mono Ioo_subset_Icc_self (subset_univ _))
  have : LocallyConnectedSpace φ.Carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  refine (nonterminalDensity_nonneg hI₀ P₀.conjugate _).lt_of_ne' fun hzero => ?_
  have hp0 : φ.chartConjugateDensity hJI hJc μ s p = 0 := by
    rw [← regularPartConjugateDensity_toSpaceTime_eq hJI hJc μ (exists_gt_mem_nonterminalTimes hI₀)
      φ hs hsJ p]
    exact hzero
  -- the strong maximum principle on the component of `p`
  have hz := RicciFlow.Analysis.Parabolic.BackwardPositivity.conjugateHeat_zero_on_of_zero
    φ.metric hg isOpen_connectedComponent isConnected_connectedComponent.isPreconnected hR
    (φ.chartConjugateDensity hJI hJc μ) (hjs.mono (prod_mono subset_rfl (subset_univ _)))
    (fun σ hσ y _ => φ.chartConjugateDensity_nonneg hJI hJc μ (hJcc (Ioo_subset_Icc_self hσ))
      (hIcc (Ioo_subset_Icc_self hσ)) ⟨r, hrJ, hrφ, hσ.2.trans hdr⟩ y)
    (fun σ hσ y _ => hpde σ hσ y) ⟨hcs, hsd⟩ mem_connectedComponent hp0
  -- at a later time `s′`, the image of the component is open and null
  set s' := ((s : ℝ) + ((s : ℝ) + r) / 2) / 2 with hs'
  have hss' : (s : ℝ) < s' := by linarith
  have hs'd : s' < ((s : ℝ) + r) / 2 := by linarith
  have hs'c : s' ∈ Icc c (((s : ℝ) + r) / 2) := ⟨by linarith, hs'd.le⟩
  have hs'φ := hIcc hs'c
  have hs'J := hJcc hs'c
  have hacc : IsLeftAccumulationTime P₀.times s' :=
    isLeftAccumulationTime_of_ordConnected hI₀ ⟨s', hJI hs'J⟩ ⟨⟨s, hsI⟩, hss'⟩
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨s', hs'φ⟩ hacc
  have : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  have hUo : IsOpen (connectedComponent p) := isOpen_connectedComponent
  have h0 : (μ.probability ⟨s', hs'J⟩ : Measure ((P₀.flow.restrict hJI).Slice ⟨s', hs'J⟩))
      (φ.slice ⟨s', hs'φ⟩ '' connectedComponent p) = 0 :=
    (hemb.measurableEmbedding.comap_apply _ _).symm.trans <|
      (congrArg (fun m => m (connectedComponent p))
        (φ.comap_eq_withDensity_chartConjugateDensity hJI hJc μ hs'J hs'φ
          ⟨r, hrJ, hrφ, hs'd.trans hdr⟩)).trans <|
        (withDensity_apply _ hUo.measurableSet).trans <|
          setLIntegral_eq_zero hUo.measurableSet fun q hq =>
            ENNReal.ofReal_eq_zero.2 (hz s' ⟨hss'.le, hs'd⟩ q hq).le
  -- full support of the pair at `s′`
  have hsupp := P₀.fullSupport ⟨s', hJI hs'J⟩
  exact ((Measure.mem_support_iff_forall _).1
    (eq_univ_iff_forall.1 hsupp (φ.slice ⟨s', hs'φ⟩ p)) _
    ((hemb.isOpenMap _ hUo).mem_nhds (mem_image_of_mem _ mem_connectedComponent))).ne' h0

/-! ## 0d, T0 and dim: on a stage -/

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **B6.0d: the vanishing time on a stage ball** (TeX l.6264–6265: "by the strong maximum
principle there is some time `T*` …"). Let `v ≥ 0` be smooth on `(a, b) × M′`, `a < b`, and solve
the conjugate heat equation of the stage's limit flow (as the density limit of
`exists_density_limit_along_subseq` does), and `r′ < r`. On the ball `B_{g′_0}(x′, r′)`, which is
open and preconnected (`St.ball`), there is `T_s ∈ [a, b]` with `v > 0` on `(a, T_s) × B` and
`v = 0` on `[T_s, b) × B`: B5 (`conjugateHeat_exists_vanishingTime`), with the joint smoothness
and the scalar curvature of the limit flow from `IsRicciFlowOn` on `[a, b]`. -/
theorem ParabolicStage.exists_vanishingTime
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hab : a < b)
    {v : ℝ × St.domain → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ))
    (hv0 : ∀ z ∈ Ioo a b ×ˢ (univ : Set St.domain), 0 ≤ v z)
    (hpde : ∀ σ ∈ Ioo a b, ∀ x : St.domain, HasDerivAt (fun σ' => v (σ', x))
      (-(DifferentialGeometry.Geometry.Operator.laplacian
          (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
          (fun z => v (σ, z)) x -
        metricScalarAt (St.limit σ) x * v (σ, x))) σ)
    {r' : ℝ} (hr' : r' < r) :
    ∃ Ts ∈ Icc a b,
      (∀ σ ∈ Ioo a Ts, ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
        0 < v (σ, y)) ∧
      ∀ σ ∈ Ioo a b, Ts ≤ σ → ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
        v (σ, y) = 0 :=
  RicciFlow.Analysis.Parabolic.BackwardPositivity.conjugateHeat_exists_vanishingTime St.limit hab
    ((St.isRicciFlowOn_limit.mono Ioo_subset_Icc_self).contMDiffOn_of_isOpen isOpen_Ioo)
    (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _) (St.ball r' hr').2
    ((St.isRicciFlowOn_limit.isSolutionOn_closed hab subset_rfl).scalarCont.mono
      (prod_mono Ioo_subset_Icc_self (subset_univ _)))
    (fun σ x => v (σ, x)) (hv.mono (prod_mono subset_rfl (subset_univ _)))
    (fun σ hσ x _ => hv0 (σ, x) ⟨hσ, mem_univ _⟩) (fun σ hσ x _ => hpde σ hσ x)

/-- The base-time chart point of the centre is `x_{sub k}` (`center_eq`, at `σ = 0`). -/
private theorem ParabolicStage.toSpaceTime_center_add_zero
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ)
    (h : ((xs (St.sub k)).time : ℝ) + 0 ∈ (St.chart k).times) :
    (St.chart k).toSpaceTime (St.toCarrier k ⟨St.center, St.center_mem⟩, ⟨_, h⟩) =
      xs (St.sub k) := by
  have h' : ((xs (St.sub k)).time : ℝ) ∈ (St.chart k).times := by simpa using h
  refine Eq.trans ?_ (St.center_eq k h')
  exact congrArg (fun u : (St.chart k).times =>
    (St.chart k).toSpaceTime (St.toCarrier k ⟨St.center, St.center_mem⟩, u))
    (Subtype.ext (add_zero _))

/-- The core of `density_limit_pos_center`, for a stage whose own setting has `x_∞ ∈ R*`: a member
at `x_∞` (R1), B3 on the stage at `(0, x′)` (R2), and 0a. -/
private theorem ParabolicStage.density_limit_pos_center_core {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hR : xInf ∈ smoothSet C J hI hIn hcompat) (hx : xInf ∈ (P none).flow.regularPart)
    (ha0 : a < 0) (hb0 : 0 < b) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {v : ℝ × St.domain → ℝ}
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (κ k)) (St.toCarrier (κ k))
        (nonterminalDensity (hI (some (St.sub (κ k)))) (P (some (St.sub (κ k)))).conjugate)
        (((xs (St.sub (κ k))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ)) :
    0 < v (0, ⟨St.center, St.center_mem⟩) := by
  obtain ⟨s, hs, hbs⟩ := hb
  have hlt : (xInf.time : ℝ) < s := by linarith
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hb0⟩
  -- a member at `x_∞` (R1)
  obtain ⟨ns, hns, hat⟩ := St.exists_atlas_point hS strictMono_id
  obtain ⟨K, p, t, hpt, ht⟩ := hat xInf hR ⟨s, hs, hlt⟩
  have hns' : StrictMono (id ∘ ns) := strictMono_id.comp hns
  -- the stage points at `(0, x′)` are the points `x_{sub k}`
  have hbase : ∀ ys : ∀ k, (P (some (St.sub ((id ∘ ns) k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub ((id ∘ ns) k))).time : ℝ) + 0 ∈ (St.chart ((id ∘ ns) k)).times),
        ys k = (St.chart ((id ∘ ns) k)).toSpaceTime
          (St.toCarrier ((id ∘ ns) k) ⟨St.center, St.center_mem⟩, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ id ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ id ∘ ns))) xInf ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ id ∘ ns))) xInf ys o).point) J := by
    intro ys hys
    obtain rfl : ys = fun k => xs (St.sub ((id ∘ ns) k)) := funext fun k =>
      (hys k (St.times_mem _ 0 (Ioo_subset_Icc_self h0))).trans
        (St.toSpaceTime_center_add_zero _ _)
    exact (pointConvergesWithin_congr (extend_comp _ xInf xs) J).mp
      (hconv.comp_strictMono (St.strictMono_sub.comp hns'))
  -- B3 on the stage (R2), clause (a) at `(0, x′)`
  obtain ⟨κ, -, W, -, hcW, δ, hδ, -, hδint, χ, hχ0, -, -, -, -, ha⟩ :=
    St.local_identification hS hns' K ⟨St.center, St.center_mem⟩ p t ht h0 hpt
      (add_zero _).symm hbase
  have hσ0 : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
  have hσK := interior_subset (hδint 0 hσ0)
  have htx : (t : ℝ) = xInf.time := by
    simpa only [RegularChart.toSpaceTime_time] using
      congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpt
  have hpt' : K.lim.toSpaceTime (χ ⟨St.center, St.center_mem⟩, ⟨_, hσK⟩) = xInf := by
    refine Eq.trans ?_ hpt
    rw [hχ0]
    exact congrArg (fun u : K.lim.times => K.lim.toSpaceTime (p, u))
      (Subtype.ext ((add_zero _).trans htx.symm))
  rw [ha v (hlim _ hns') _ hcW 0 hσ0 hσK, hpt']
  -- 0a at `x_∞`, with an earlier time (`I^∞` is left-open) and a later one
  obtain ⟨s₀, hs₀, hs₀x⟩ := hS.leftOpen none _ ((P none).subset xInf.time.2)
  exact nonterminalDensity_pos_of_mem_regularPart (P none) (hI none) hx
    ⟨s₀, hS.fullyDefined none hs₀, hs₀x⟩ ⟨s, hS.fullyDefined none hs, hlt⟩

/-- **B6.T0: `v′(0, x′) > 0`** (TeX l.6264: the time `T*` of the strong maximum principle is
positive). Let `v′` be the locally uniform limit along `φ ∘ κ`, for every `κ`, of the stage
densities (as `exists_density_limit_along_subseq` provides), and let `x_∞` be regular and in `R*`
of the subsequence `St.sub ∘ φ` (B6.W1's output at the centre). Then `v′(0, x′) > 0`: on the own
stage of `St.reindex φ`, a member at `x_∞` (R1) and B3 at `(0, x′)` (R2) give
`v′(0, x′) = v^∞(x_∞)` (the stage points at `(0, x′)` are the `x_{sub k}`, `center_eq`), and
B6.0a. Deviation from the plan: `hR` replaces the plan's `hP`, from which B6-2 derives it. -/
theorem ParabolicStage.density_limit_pos_center {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart)
    (ha0 : a < 0) (hb0 : 0 < b) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hR : xInf ∈ smoothSet (P := fun o => P (o.map (St.sub ∘ φ)))
      (C.reindex (Option.map (St.sub ∘ φ))) J (fun o => hI (o.map (St.sub ∘ φ)))
      (fun o => hIn (o.map (St.sub ∘ φ))) (fun o => hcompat (o.map (St.sub ∘ φ))))
    {v : ℝ × St.domain → ℝ}
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ)) :
    0 < v (0, ⟨St.center, St.center_mem⟩) :=
  (St.reindex φ hφ).ownStage.density_limit_pos_center_core
    (hS.comp_strictMono (St.strictMono_sub.comp hφ))
    ((St.reindex φ hφ).ownStage_pointConvergesWithin hconv) hR hx ha0 hb0 hb hlim

/-- **B6.dim: the dimension conjunct** (for the SI bridge, lead's §3 / R-B8P; TeX l.6244–6256,
Claim 9.24.1, whose isometry `χ` is between flows of one dimension): if the stage points at
`(σ, y)` converge within `𝔉` along `St.sub ∘ μ` to `w`, with `w ∈ R*` of that subsequence below a
time of `I^∞`, then every regular chart of `X^∞` through `w` has the stage's dimension. Route: a
member `K` at `w` (`exists_atlas_point` in the setting along `St.sub ∘ μ`), `K.convergesIff_self`
puts the stage points in the stage charts of `K` for large `k`, and the dimension is preserved by
the local diffeomorphisms `St.toCarrier`, `K.toCarrier` and between regular charts through one
point (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`), as in B3. With B4ab's (b) this supplies
`φ.dim = St.dim` in `StageIdentification.isometry` without changing B4ab. -/
theorem ParabolicStage.dim_eq_of_pointConvergesWithin {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {μ : ℕ → ℕ} (hμ : StrictMono μ)
    {σ : ℝ} (hσ : σ ∈ Ioo a b) {y : St.domain} {w : (P none).flow.SpaceTime}
    (hw : w ∈ smoothSet (P := fun o => P (o.map (St.sub ∘ μ)))
      (C.reindex (Option.map (St.sub ∘ μ))) J (fun o => hI (o.map (St.sub ∘ μ)))
      (fun o => hIn (o.map (St.sub ∘ μ))) (fun o => hcompat (o.map (St.sub ∘ μ))))
    (htop : ∃ s ∈ I none, (w.time : ℝ) < s)
    (hconv : ∀ ys : ∀ k, (P (some (St.sub (μ k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (μ k))).time : ℝ) + σ ∈ (St.chart (μ k)).times),
        ys k = (St.chart (μ k)).toSpaceTime (St.toCarrier (μ k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ μ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ μ))) w ys o).point) J)
    (φ : (P none).flow.RegularChart) (q : φ.Carrier) (t : φ.times)
    (hφ : φ.toSpaceTime (q, t) = w) :
    φ.dim = St.dim := by
  have hσI := Ioo_subset_Icc_self hσ
  -- a member at `w`, along a further subsequence `ns`
  obtain ⟨ns, hns, hat⟩ := SmoothConvergence.exists_atlas_point
    (hS.comp_strictMono (St.strictMono_sub.comp hμ))
    (fun o => hI (o.map (St.sub ∘ μ))) (fun o => hIn (o.map (St.sub ∘ μ)))
    (fun o => hcompat (o.map (St.sub ∘ μ))) strictMono_id
  obtain ⟨K, p, t', hpt, -⟩ := hat w hw htop
  -- the stage points converge to `K.lim (p, t')` along `ns`
  have hc := (pointConvergesWithin_congr (extend_comp (P := fun o => P (o.map (St.sub ∘ μ)))
    (id ∘ ns) w _) J).mp ((hconv (fun k => (St.chart (μ k)).toSpaceTime
      (St.toCarrier (μ k) y, ⟨_, St.times_mem (μ k) σ hσI⟩)) fun _ _ => rfl).comp_strictMono
      (strictMono_id.comp hns))
  rw [← hpt] at hc
  obtain ⟨qs, hqev, -⟩ := (K.convergesIff_self p t' _).1 hc
  obtain ⟨n, ⟨hn, -, e⟩, -, -, hldk⟩ := (hqev.and K.eventually_embedding).exists
  have h1 : St.dim = (St.chart (μ (ns n))).dim :=
    dim_eq_of_isLocalDiffeomorphAt (St.isLocalDiffeomorph _ y)
  have h2 : (K.chart n).dim = (St.chart (μ (ns n))).dim :=
    RegularChart.dim_eq_of_toSpaceTime_eq_of_mem (K.chart n) (St.chart (μ (ns n))) hn
      (St.times_mem (μ (ns n)) σ hσI) e
  have h3 : K.lim.dim = (K.chart n).dim := dim_eq_of_isLocalDiffeomorphAt (hldk p)
  have h4 : φ.dim = K.lim.dim :=
    RegularChart.dim_eq_of_toSpaceTime_eq_of_mem φ K.lim t.2 t'.2 (hφ.trans hpt.symm)
  exact h4.trans (h3.trans (h2.trans h1.symm))

end Bamler.MetricFlow.SmoothConvergence
