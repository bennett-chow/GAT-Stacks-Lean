/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateMass
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness
import RicciFlow.Geometry.Manifold.IsolatedPoints
import RicciFlow.MeasureTheory.Measure.FiniteMixture
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-!
# Finite mixtures of conjugate heat kernels (Claim 9.24.1(c))

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252; proof l.6262: linearity for finite mixtures, a limit argument in general). Lane
B4c-G, steps (iv)–(v) of scout S-924C's plan (§1.2, risks R5, R7), refining S-924B §2 "B4".
`ParabolicStage.exists_mixture_extension` (B4c.4, **C given** its hypotheses): the stage extension
of `∑ c_i K(x_i, ·)` with slice masses `≤ 1` (B4c.3's route with B4c.1m, then linearity).
`isChartDensityBefore_conjugateFlowFrom_mixture` (**P**): the chart density of a mixture flow.
`RegularChart.exists_tendsto_mixture_density` (**P**): mixture densities converge to `ṽ` at a
chart point along a subsequence (L6c's mechanism: B4c.0c, G3, Q2 with the Feller property;
dimension `0` by the clopen set `ψ_t({p})`). No K. V-9 (Claims 2, 4(e), 4(f)): kernels and
densities are read only before their terminal times.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter MetricFlow.Correspondence

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- A heat kernel `K(x, ·)` of a metric flow on a left-open interval is nonnegative everywhere
(Theorem 9.24, Claim 9.24.1(c), TeX l.6259; S-924C step (iv) on S-924B's B4 plan): on the regular
part before `t(x)` by `regularPartHeatKernel_nonneg`, and `0` elsewhere. V-9 (Claim 4(e)): the
kernel is read only before `t(x)`. -/
private theorem regularPartHeatKernel_nonneg_of {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (hI : I'.OrdConnected) (hIl : ∀ t ∈ I', ∃ s ∈ I', s < t) (x z : F.SpaceTime) :
    0 ≤ F.regularPartHeatKernel x z := by
  by_cases h : z ∈ F.regularPart ∧ (z.time : ℝ) < x.time
  · exact regularPartHeatKernel_nonneg hI hIl h.1 h.2
  · exact (regularPartHeatKernel_of_not_mem h).ge

section Stage

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **Linearity of the conjugate heat equation on the stage** (Theorem 9.24, Claim 9.24.1(c),
TeX l.6262, "by linearity"; S-924C step (iv) on S-924B's B4 plan): nonnegative combinations of
smooth nonnegative solutions on `(a', b') × domain` are smooth nonnegative solutions; the
Laplacian is additive and homogeneous on smooth slices. V-9: no correction bears on this step. -/
private theorem isConjugateSolutionOn_finsetSum
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {a' b' : ℝ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (w : ι → ℝ × St.domain → ℝ)
    (hw : ∀ i ∈ s, St.IsConjugateSolutionOn a' b' (w i)) :
    St.IsConjugateSolutionOn a' b' fun z => ∑ i ∈ s, c i * w i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contMDiffOn_const, fun _ _ => le_rfl, fun σ _ x =>
      (hasDerivAt_const σ (0 : ℝ)).congr_deriv ?_⟩
    rw [laplacian_const]
    ring
  | @insert j s hj ih =>
    obtain ⟨h1, h2, h3⟩ := hw j (Finset.mem_insert_self j s)
    obtain ⟨k1, k2, k3⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      fun i hi => hw i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    refine ⟨(contMDiffOn_const.mul h1).add k1, fun z hz => add_nonneg
      (mul_nonneg (hc j (Finset.mem_insert_self j s)) (h2 z hz)) (k2 z hz), fun σ hσ x => ?_⟩
    have hsl : ContMDiff (𝓡 St.dim) (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) ∞
        fun y : St.domain => (σ, y) := contMDiff_const.prodMk contMDiff_id
    have hm : ∀ y : St.domain, (σ, y) ∈ Ioo a' b' ×ˢ (univ : Set St.domain) :=
      fun y => ⟨hσ, mem_univ y⟩
    have e1 : ContMDiff (𝓡 St.dim) 𝓘(ℝ, ℝ) ∞ fun y => w j (σ, y) := h1.comp_contMDiff hsl hm
    have e2 : ContMDiff (𝓡 St.dim) 𝓘(ℝ, ℝ) ∞ fun y => ∑ i ∈ s, c i * w i (σ, y) :=
      k1.comp_contMDiff hsl hm
    have e3 : ContMDiff (𝓡 St.dim) 𝓘(ℝ, ℝ) ∞ fun y => c j * w j (σ, y) := contMDiff_const.mul e1
    have hlap : laplacian (LeviCivita (St.limit σ)) (St.limit σ)
        (fun y => c j * w j (σ, y) + ∑ i ∈ s, c i * w i (σ, y)) x =
        c j * laplacian (LeviCivita (St.limit σ)) (St.limit σ) (fun y => w j (σ, y)) x +
          laplacian (LeviCivita (St.limit σ)) (St.limit σ)
            (fun y => ∑ i ∈ s, c i * w i (σ, y)) x := by
      have hf : (fun y => c j * w j (σ, y)) = c j • fun y => w j (σ, y) := rfl
      rw [laplacian_add_at _ _ (Eventually.of_forall fun y => (e3 y).mdifferentiableAt (by simp))
        (Eventually.of_forall fun y => (e2 y).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt _ (e3 x)).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt _ (e2 x)).mdifferentiableAt (by simp)), hf,
        laplacian_smul_at _ _ (c j) (Eventually.of_forall fun y => (e1 y).mdifferentiableAt
          (by simp)) ((gradientFun_contMDiffAt _ (e1 x)).mdifferentiableAt (by simp))]
    refine (((h3 σ hσ x).const_mul (c j)).add (k3 σ hσ x)).congr_deriv ?_
    rw [hlap]
    ring

/-- **B4c.3 with the mass bound** (Theorem 9.24, Claim 9.24.1(c), TeX l.6257–6261; S-924C steps
B4c.3 and B4c.1m on S-924B's B4 plan): the proof of `ParabolicStage.exists_kernel_extension`
(Theorem 6.19, B4c.1, B4c.2s), with B4c.1m applied to the same limit. V-9 (Claim 4(e)): `K(x̃, ·)`
is used only before `t(x̃)`. -/
private theorem exists_kernel_extension_with_mass {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    (xInf : (P none).flow.SpaceTime)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    {b' : ℝ} (hb' : b' ≤ b) (xt : (P none).flow.SpaceTime)
    (hxt : (xInf.time : ℝ) + b' < xt.time) :
    ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' w ∧
      St.IdentifiesWith C J b' w ((P none).flow.regularPartHeatKernel xt) ∧
      ∀ σ ∈ Ioo a b', ∫⁻ y, ENNReal.ofReal (w (σ, y))
        ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) ≤ 1 := by
  obtain ⟨x, hx⟩ := hS.exists_pointConvergesWithin_extend xt xs
  obtain ⟨hT, hμ⟩ := (pointConvergesWithin_iff C _ _ J).1 hx
  have hIl : ∀ o, ∀ t ∈ (P o).times, ∃ s ∈ (P o).times, s < t := fun o => by
    rw [(P o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  have hv0 : ∀ o z, 0 ≤ (P o).flow.regularPartHeatKernel (extend xt x o) z := fun o =>
    regularPartHeatKernel_nonneg_of (hS.ordConnected_times o) (hIl o) _
  have hv := fun o => isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times o)
    (hIl o) (extend xt x o)
  have hTk : ∀ᶠ k in atTop,
      ((xs (St.sub k)).time : ℝ) + b' ≤ ((extend xt x (some (St.sub k))).time : ℝ) := by
    have h1 := ((hbase.add_const b').sub hT).comp St.strictMono_sub.tendsto_atTop
    filter_upwards [h1.eventually (gt_mem_nhds (sub_neg.2 hxt))] with k hk
    exact (sub_neg.1 hk).le
  obtain ⟨φ, hφ, w, hw, hconv⟩ := St.exists_conjugate_limit_of_isOfLocalFlowLimit hSt hb'
    (fun o => ((extend xt x o).time : ℝ)) hTk _ _ hv0 hv
  exact ⟨w, hw, St.eq_of_cInfLocConvergesOn_of_pointConvergesWithin hS hb' _ hT _ _ hv0 hμ hv hφ
    hconv xInf hbase hxt.le ⟨xt.time, (P none).subset xt.time.2, hxt.le⟩,
    St.lintegral_le_one_of_cInfLocConvergesOn hb' _ hTk _ _ hv0 hv hφ hconv⟩

/-- **B4c.4: Claim 9.24.1(c) for finite convex combinations of conjugate heat kernels** (Theorem
9.24, TeX l.6252, proof l.6262, "by linearity"; S-924C step (iv) on S-924B's B4 plan, with the
lead's `IdentifiesWith`). For points `x_i` of `X^∞` later than `t(x∞) + b'` and weights `c_i ≥ 0`,
`∑ c_i ≤ 1`, the density `∑ c_i K(x_i, ·)` extends to a smooth `w ≥ 0` solving the conjugate heat
equation of the limit flow on `(a, b') × domain`, identifying with it, with slice masses `≤ 1`:
the sum of B4c.3's extensions (masses by B4c.1m). Label **C given** its hypotheses (the `χ`-free
form; V-9 Claim 4(e): each kernel is read before its base time). -/
theorem ParabolicStage.exists_mixture_extension {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    (xInf : (P none).flow.SpaceTime)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    {b' : ℝ} (hb' : b' ≤ b) {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (hc : ∑ i ∈ s, c i ≤ 1)
    (x : ι → (P none).flow.SpaceTime) (hx : ∀ i ∈ s, (xInf.time : ℝ) + b' < (x i).time) :
    ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' w ∧
      St.IdentifiesWith C J b' w
        (fun z => ∑ i ∈ s, (c i : ℝ) * (P none).flow.regularPartHeatKernel (x i) z) ∧
      ∀ σ ∈ Ioo a b', ∫⁻ y, ENNReal.ofReal (w (σ, y))
        ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) ≤ 1 := by
  classical
  have := borelSpace_borelOf St.domain
  have key : ∀ i, ∃ w : ℝ × St.domain → ℝ, i ∈ s → St.IsConjugateSolutionOn a b' w ∧
      St.IdentifiesWith C J b' w ((P none).flow.regularPartHeatKernel (x i)) ∧
      ∀ σ ∈ Ioo a b', ∫⁻ y, ENNReal.ofReal (w (σ, y))
        ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) ≤ 1 := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨w, hw⟩ := exists_kernel_extension_with_mass hS St hSt xInf hbase hb' (x i) (hx i hi)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose w hw using key
  refine ⟨fun z => ∑ i ∈ s, (c i : ℝ) * w i z, isConjugateSolutionOn_finsetSum St s _
    (fun i _ => (c i).coe_nonneg) w fun i hi => (hw i hi).1, ?_, fun σ hσ => ?_⟩
  · intro σ hσ y z hz ys hys hconv
    exact Finset.sum_congr rfl fun i hi =>
      congrArg _ ((hw i hi).2.1 σ hσ y z hz ys hys hconv)
  · have hm : ∀ i ∈ s, Measurable fun y : St.domain => ENNReal.ofReal (w i (σ, y)) :=
      fun i hi => (((hw i hi).1.1.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        fun y => ⟨hσ, mem_univ y⟩).continuous.measurable).ennreal_ofReal
    calc ∫⁻ y, ENNReal.ofReal (∑ i ∈ s, (c i : ℝ) * w i (σ, y))
          ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ)
        = ∫⁻ y, ∑ i ∈ s, (c i : ℝ≥0∞) * ENNReal.ofReal (w i (σ, y))
          ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) := lintegral_congr fun y => by
          rw [ENNReal.ofReal_sum_of_nonneg fun i hi =>
            mul_nonneg (c i).coe_nonneg ((hw i hi).1.2.1 _ ⟨hσ, mem_univ y⟩)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_mul (c i).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ = ∑ i ∈ s, (c i : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (w i (σ, y))
          ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) := by
          rw [lintegral_finsetSum s fun i hi => (hm i hi).const_mul _]
          exact Finset.sum_congr rfl fun i hi => lintegral_const_mul _ (hm i hi)
      _ ≤ ∑ i ∈ s, (c i : ℝ≥0∞) :=
          Finset.sum_le_sum fun i hi => mul_le_of_le_one_right' ((hw i hi).2.2 σ hσ)
      _ ≤ 1 := by
          rw [← ENNReal.ofNNReal_finsetSum]
          exact_mod_cast hc

end Stage

/-! ### Mixtures on a fixed metric flow -/

section Fixed

variable {I' : Set ℝ} {F : MetricFlow.{u} I'}

/-- **The chart density of a finite mixture of conjugate heat kernels** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6262, "by linearity"; S-924C step (v) on S-924B's B4 plan, L6c's
`exists_mixture_density_of_kernel` on regular charts): the flow generated before `T` by
`∑_{x ∈ s} c_x δ_x` has chart density `∑_{x ∈ s} c_x K((T, x), ·)`, kernel row by kernel row
(`isChartDensityBefore_regularPartHeatKernel`). V-9 (Claim 4(e)): read before `T`. -/
theorem isChartDensityBefore_conjugateFlowFrom_mixture (hI : I'.OrdConnected)
    (hIl : ∀ t ∈ I', ∃ s ∈ I', s < t) (T : I') (m : ProbabilityMeasure (F.Slice T))
    (s : Finset (F.Slice T)) (c : F.Slice T → ℝ≥0)
    (hm : (m : Measure (F.Slice T)) = ∑ x ∈ s, c x • Measure.dirac x) :
    IsChartDensityBefore F T (conjugateFlowFrom F T m inter_subset_left fun _ h => h.2.le)
      (fun z => ∑ x ∈ s, (c x : ℝ) * F.regularPartHeatKernel ⟨T, x⟩ z) := by
  classical
  intro φ t ht htT
  have := borelSpace_borelOf φ.Carrier
  have hι := φ.measurableEmbedding_slice ht.1
    (isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset ht.1))
  have hk := fun x : F.Slice T =>
    isChartDensityBefore_regularPartHeatKernel hI hIl (⟨T, x⟩ : F.SpaceTime) φ t ht htT
  refine ⟨continuous_finsetSum s fun x _ => continuous_const.mul (hk x).1, ?_⟩
  have hmeas : ∀ x, Measurable fun y => ENNReal.ofReal
      (F.regularPartHeatKernel ⟨T, x⟩ (φ.toSpaceTime (y, ⟨t, ht.1⟩))) := fun x =>
    ENNReal.measurable_ofReal.comp (hk x).1.measurable
  change Measure.comap _ (F.kernel ⟨t, φ.times_subset ht.1⟩ T htT.le ∘ₘ (m : Measure _)) = _
  rw [hm, Measure.comp_finsetSum_smul_dirac]
  ext S hS
  rw [hι.comap_apply, Measure.coe_finsetSum, Finset.sum_apply, withDensity_apply _ hS]
  have hsum : ∀ y, ENNReal.ofReal (∑ x ∈ s, (c x : ℝ) *
      F.regularPartHeatKernel ⟨T, x⟩ (φ.toSpaceTime (y, ⟨t, ht.1⟩))) =
      ∑ x ∈ s, (c x : ℝ≥0∞) * ENNReal.ofReal
        (F.regularPartHeatKernel ⟨T, x⟩ (φ.toSpaceTime (y, ⟨t, ht.1⟩))) := fun y => by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ =>
      mul_nonneg (c x).coe_nonneg (regularPartHeatKernel_nonneg_of hI hIl _ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_mul (c x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  simp only [hsum]
  rw [lintegral_finsetSum s fun x _ => (hmeas x).const_mul (c x : ℝ≥0∞)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_const_mul _ (hmeas x), Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  congr 1
  exact (hι.comap_apply _ S).symm.trans
    ((congrArg (fun ν : Measure φ.Carrier => ν S) (hk x).2).trans (withDensity_apply _ hS))

/-- **Vague convergence of the generated flows at an earlier time** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6262, the limit argument; S-924C step (v) on S-924B's B4 plan, L6c's
mechanism): if `m_j → ν` weakly at time `T`, then `K(r, T) ∘ m_j → K(r, T) ∘ ν` against continuous
compactly supported functions, by the Feller property `continuous_kernelProbability`. V-9: no
correction bears on this step. -/
private theorem tendsto_integral_kernel_comp {r T : I'} (hrT : (r : ℝ) ≤ T)
    {m : ℕ → ProbabilityMeasure (F.Slice T)} {ν : ProbabilityMeasure (F.Slice T)}
    (hlim : Tendsto m atTop (𝓝 ν)) (f : F.Slice r → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun j => ∫ y, f y ∂(F.kernel r T hrT ∘ₘ (m j : Measure (F.Slice T)))) atTop
      (𝓝 (∫ y, f y ∂(F.kernel r T hrT ∘ₘ (ν : Measure (F.Slice T))))) := by
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
  have hGc : Continuous fun x => ∫ y, f y ∂(F.kernelProbability r T hrT x).toMeasure :=
    ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
      (F.continuous_kernelProbability _ _ hrT)
      (BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB)
  have hGb : ∀ x, ‖∫ y, f y ∂(F.kernelProbability r T hrT x).toMeasure‖ ≤ B := fun x => by
    simpa using norm_integral_le_of_norm_le_const
      (μ := (F.kernelProbability r T hrT x).toMeasure) (Eventually.of_forall hB)
  have hint : ∀ ρ : ProbabilityMeasure (F.Slice T),
      ∫ y, f y ∂(F.kernel r T hrT ∘ₘ (ρ : Measure _)) =
        ∫ x, BoundedContinuousFunction.ofNormedAddCommGroup _ hGc B hGb x ∂(ρ : Measure _) :=
    fun ρ => by
      rw [Measure.integral_kernel_comp (ρ : Measure _) (F.kernel r T hrT) f
        (hf.integrable_of_hasCompactSupport hfc)]
      rfl
  rw [hint ν]
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) _).congr fun j =>
    (hint (m j)).symm

/-- **Mixture densities converge to the density of the limit flow** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6262, "via a limit argument"; S-924C step (v), risks R5, R7, on S-924B's
B4 plan). If finite mixtures `m_j` converge weakly to `μ̃_T`, `μ̃` a conjugate heat flow before
`t* > T` with nonnegative chart density `ṽ`, then at `ψ(p, t)`, `t` interior and `t < T`, along a
subsequence `∑ c_j(x) K((T, x), ψ(p, t)) → ṽ(ψ(p, t))`: B4c.0c on a window, G3, and Q2 with
`μ̃_t = K(t, T) ∘ μ̃_T`; in dimension `0`, the clopen set `ψ_t({p})`. Label **P** from its
hypotheses. V-9 (Claims 4(e), 4(f)): read before `T < t*`. -/
theorem RegularChart.exists_tendsto_mixture_density (hI : I'.OrdConnected)
    (hIl : ∀ t ∈ I', ∃ s ∈ I', s < t) {tstar : ℝ}
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio tstar ⊆ I')).ConjugateHeatFlow)
    (vt : F.SpaceTime → ℝ) (hvt0 : ∀ z, 0 ≤ vt z) (hvt : IsChartDensityBefore F tstar μ vt)
    {T : ℝ} (hT : T ∈ I' ∩ Iio tstar) (s : ℕ → Finset (F.Slice ⟨T, hT.1⟩))
    (c : ℕ → F.Slice ⟨T, hT.1⟩ → ℝ≥0) (m : ℕ → ProbabilityMeasure (F.Slice ⟨T, hT.1⟩))
    (hm : ∀ j, (m j : Measure (F.Slice ⟨T, hT.1⟩)) = ∑ x ∈ s j, c j x • Measure.dirac x)
    (hlim : Tendsto m atTop (𝓝 (μ.probability ⟨T, hT⟩)))
    (ψ : F.RegularChart) (p : ψ.Carrier) {t : ℝ} (ht : t ∈ interior ψ.times) (htT : t < T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => ∑ x ∈ s (φ j), (c (φ j) x : ℝ) *
        F.regularPartHeatKernel ⟨⟨T, hT.1⟩, x⟩ (ψ.toSpaceTime (p, ⟨t, interior_subset ht⟩)))
      atTop (𝓝 (vt (ψ.toSpaceTime (p, ⟨t, interior_subset ht⟩)))) := by
  classical
  have := borelSpace_borelOf ψ.Carrier
  have ht' : t ∈ ψ.times := interior_subset ht
  have hio : ∀ q ∈ interior ψ.times, q ∈ ψ.openTimes := fun q hq =>
    ⟨interior_subset hq, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hq)⟩
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl (ψ.times_subset ht')
  have hι := ψ.isOpenEmbedding_slice ht' hacc
  set vm : ℕ → F.SpaceTime → ℝ := fun j z =>
    ∑ x ∈ s j, (c j x : ℝ) * F.regularPartHeatKernel ⟨⟨T, hT.1⟩, x⟩ z with hvm
  have hvm0 : ∀ j z, 0 ≤ vm j z := fun j z => Finset.sum_nonneg fun x _ =>
    mul_nonneg (c j x).coe_nonneg (regularPartHeatKernel_nonneg_of hI hIl _ _)
  have hD := fun j =>
    isChartDensityBefore_conjugateFlowFrom_mixture hI hIl ⟨T, hT.1⟩ (m j) (s j) (c j) (hm j)
  let μt : ProbabilityMeasure (F.Slice ⟨t, ψ.times_subset ht'⟩) :=
    μ.probability ⟨t, ⟨ψ.times_subset ht', htT.trans hT.2⟩⟩
  have hrep : μt.toMeasure = F.kernel ⟨t, ψ.times_subset ht'⟩ ⟨T, hT.1⟩ htT.le ∘ₘ
      @ProbabilityMeasure.toMeasure (F.Slice ⟨T, hT.1⟩) _ (μ.probability ⟨T, hT⟩) :=
    μ.reproduction _ _ htT.le
  have hmix : ∀ j, Measure.comap (ψ.slice ⟨t, ht'⟩)
      (F.kernel ⟨t, ψ.times_subset ht'⟩ ⟨T, hT.1⟩ htT.le ∘ₘ (m j : Measure _)) =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric t)).withDensity
        fun y => ENNReal.ofReal (vm j (ψ.toSpaceTime (y, ⟨t, ht'⟩))) := fun j =>
    (hD j ψ t (hio t ht) htT).2
  have hlv : _ ∧ Measure.comap (ψ.slice ⟨t, ht'⟩) μt.toMeasure = _ :=
    hvt ψ t (hio t ht) (htT.trans hT.2)
  by_cases hd : ψ.dim = 0
  · -- dimension `0`: the weak convergence on the clopen set `ψ_t({p})`
    have hpo : IsOpen ({p} : Set ψ.Carrier) := isOpen_singleton_of_eq_zero hd p
    have hme := ψ.measurableEmbedding_slice ht' hacc
    set S := ψ.slice ⟨t, ht'⟩ '' {p} with hS
    have hSo : IsOpen S := hι.isOpenMap _ hpo
    have hSc : IsClosed S := by simpa only [hS, image_singleton] using isClosed_singleton
    set V := riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric t) {p} with hV
    have hV0 : V ≠ 0 := by
      have := riemannianVolumeMeasure_isOpenPosMeasure (ψ.metric t)
      exact hpo.measure_ne_zero _ (singleton_nonempty p)
    have hVt : V ≠ ⊤ := by
      have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (ψ.metric t)
      exact isCompact_singleton.measure_lt_top.ne
    have hval : ∀ (ρ : Measure (F.Slice ⟨t, ψ.times_subset ht'⟩)) (g : ψ.Carrier → ℝ),
        Measure.comap (ψ.slice ⟨t, ht'⟩) ρ =
          (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric t)).withDensity
            (fun y => ENNReal.ofReal (g y)) → ρ S = ENNReal.ofReal (g p) * V := fun ρ g h => by
      have e := congrArg (fun ν : Measure ψ.Carrier => ν {p}) h
      simp only [hme.comap_apply, withDensity_apply _ (measurableSet_singleton p),
        lintegral_singleton] at e
      exact e
    have hf : Continuous (S.indicator (1 : F.Slice ⟨t, ψ.times_subset ht'⟩ → ℝ)) := by
      rw [← LocallyConstant.coe_charFn ℝ ⟨hSc, hSo⟩]
      exact LocallyConstant.continuous _
    have hfc : HasCompactSupport (S.indicator (1 : F.Slice ⟨t, ψ.times_subset ht'⟩ → ℝ)) :=
      HasCompactSupport.intro (isCompact_singleton.image hι.continuous) fun y hy =>
        indicator_of_notMem hy _
    have h1 := tendsto_integral_kernel_comp (r := ⟨t, ψ.times_subset ht'⟩) htT.le hlim _ hf hfc
    rw [← hrep] at h1
    simp only [integral_indicator_one hSo.measurableSet, measureReal_def,
      fun j => hval _ _ (hmix j), hval _ _ hlv.2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hvm0 _ _), ENNReal.toReal_ofReal (hvt0 _)] at h1
    have hVr : V.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hV0, hVt⟩
    have h2 := h1.div_const V.toReal
    simp only [mul_div_cancel_right₀ _ hVr] at h2
    exact ⟨id, strictMono_id, h2⟩
  · -- positive dimension: G3 on the chart, then Q2 at time `t`
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hd⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
    set δ := min ε (T - t) / 2 with hδ
    have hδ0 : 0 < δ := half_pos (lt_min hε (sub_pos.2 htT))
    have hδε : δ < ε := by linarith only [min_le_left ε (T - t), hδ0, hδ]
    have hδT : t + δ ≤ T := by linarith only [min_le_right ε (T - t), hδ0, hδ]
    have hwin : ∀ q ∈ Ioo (t + -δ) (t + δ), q ∈ ψ.openTimes := fun q hq => hio q (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hq.1, hq.2, hδε]))
    have hspec := fun j => ParabolicStage.pullFun_spec_of_isChartDensityBefore hI _ (vm j)
      (hvm0 j) (hD j) ψ hwin hδT (fun σ => ψ.metric (t + σ)) fun _ => rfl
    have hRF : IsRicciFlowOn (fun σ => ψ.metric (t + σ)) (Ioo (-δ) δ) :=
      (ψ.isRicciFlowOn.comp_const_add t).mono fun σ hσ =>
        (hwin (t + σ) ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩).1
    obtain ⟨φ, U, hφ, hUs, hUl, -, hU0⟩ := exists_conjugate_smooth_limit_of_fixed
      (by linarith only [hδ0] : -δ < δ) hRF (fun j σ y => pullFun ψ id (vm j) (t + σ, y))
      (M₀ := 1) (fun j => (hspec j).1) (fun j => (hspec j).2.1)
      (fun j σ _ y => by
        dsimp only [pullFun]
        split_ifs
        exacts [hvm0 j _, le_rfl]) fun j σ hσ => (hspec j).2.2 σ hσ
    have hsl : ContMDiff (𝓡 ψ.dim) (𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)) ∞
        fun y : ψ.Carrier => ((0 : ℝ), y) := contMDiff_const.prodMk contMDiff_id
    have h0 : ∀ y : ψ.Carrier, ((0 : ℝ), y) ∈ Ioo (-δ) δ ×ˢ (univ : Set ψ.Carrier) :=
      fun y => ⟨⟨by linarith only [hδ0], hδ0⟩, mem_univ y⟩
    have hval : ∀ j y, pullFun ψ id (vm j) (t + 0, y) = vm j (ψ.toSpaceTime (y, ⟨t, ht'⟩)) :=
      fun j y => by
        rw [add_zero]
        dsimp only [pullFun]
        rw [dite_eq_left ht']
        rfl
    have hQ := comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding
      (hs := fun _ => ψ.metric t) (h := ψ.metric t) (hRef := ψ.metric t)
      (fun K _ ε hε => ⟨0, fun _ _ => (metricDerivNormSupOn_self K 0 _ _).trans_lt hε⟩)
      (w := fun k y => pullFun ψ id (vm (φ k)) (t + 0, y)) (w' := fun y => U 0 y)
      (fun k => ((hspec (φ k)).1.comp_contMDiff hsl h0).continuous)
      (tendstoLocallyUniformlyOn_univ.1 (hUl.comp (fun y : ψ.Carrier => ((0 : ℝ), y))
        (fun y _ => h0 y) hsl.continuous.continuousOn))
      hι (fun k => F.kernel ⟨t, ψ.times_subset ht'⟩ ⟨T, hT.1⟩ htT.le ∘ₘ (m (φ k) : Measure _))
      μt.toMeasure
      (fun k => by simpa only [hval] using hmix (φ k))
      fun f hf hfc _ _ => by
        rw [hrep]
        exact (tendsto_integral_kernel_comp htT.le hlim f hf hfc).comp hφ.tendsto_atTop
    have hU0p : U 0 p = vt (ψ.toSpaceTime (p, ⟨t, ht'⟩)) :=
      ψ.density_eq_of_slice_eq_of_sigmaCompact ψ ht' ht' _ (hUs.comp_contMDiff hsl h0).continuous
        hlv.1 (fun y => hU0 0 ⟨by linarith only [hδ0], hδ0⟩ y) (fun y => hvt0 _) hQ hlv.2 rfl
    have hl0 : Tendsto (fun j => pullFun ψ id (vm (φ j)) (t + 0, p)) atTop (𝓝 (U 0 p)) :=
      hUl.tendsto_at (h0 p)
    rw [hU0p] at hl0
    exact ⟨φ, hφ, hl0.congr fun j => hval (φ j) p⟩

end Fixed

end Bamler.MetricFlow.SmoothConvergence
