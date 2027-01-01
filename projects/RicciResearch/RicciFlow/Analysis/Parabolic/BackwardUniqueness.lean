/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.FrequencyRemainder
import RicciFlow.Analysis.Parabolic.EvolvingEnergy
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Backward uniqueness on a closed evolving metric slab

ER-PDE-backward-uniqueness, EntropyRevision iteration136,
`lem:backward-uniqueness`. The nonnegative Dirichlet-energy frequency proof
handles either-sign potentials and sign-changing solutions. Metric and volume
remainders are derived and bounded on the compact slab. A metric collar is
constructed from local smoothness; the PDE and solution are never extended.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter MeasureTheory Set
open DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Backward uniqueness on a compact slab contained in the smooth metric region.
The solution is only required to be continuous at the time endpoints. -/
theorem heat_potential_eq_zero_of_terminal_zero_on_regular_slab
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    {u V : ℝ → M → ℝ}
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo a b ×ˢ univ))
    (hVc : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc a b ×ˢ univ))
    (hV : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (V t))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x + V t x * u t x) t)
    (hterminal : ∀ x, u b x = 0) : ∀ t ∈ Icc a b, ∀ x, u t x = 0 := by
  let d := RealTimeInterval.closed a b hab.le
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (d.carrier ×ˢ univ) := by
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds (hreg hp.1))).contMDiffWithinAt
  have hgd := metricFamilySmoothOn_of_contMDiffOn d g hmetric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let energy := fun t => ∫ x, (u t x) ^ 2 ∂μ t
  let dirichlet := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂μ t
  have hEcont : ContinuousOn energy (Icc a b) :=
    continuousOn_integral_sq_of_metricFamilySmoothOn hgd huc
  have hDcont : ContinuousOn dirichlet (Ioo a b) :=
    continuousOn_integral_normGradSqFun_of_metricFamilySmoothOn hgd hu
  obtain ⟨Av, hAv⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hVc.norm
  let A := max Av 0
  have hA : 0 ≤ A := le_max_right _ _
  have hAbound (t : ℝ) (ht : t ∈ Icc a b) (x : M) : |V t x| ≤ A :=
    (hAv ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)
  have hmetricReg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ univ) := by
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular hmetricReg
  have htrace0 := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    D.regular_isOpen hgram
  have htrace1 := (continuousOn_const (c := (1 / 2 : ℝ))).mul htrace0
  have htrace : ContinuousOn (fun p : ℝ × M =>
      (1 / 2) * traceTimeDerivMetric (I := I) g p.1 p.2) (Icc a b ×ˢ univ) :=
    htrace1.mono (prod_mono hreg Subset.rfl)
  obtain ⟨Kv, hKv⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image htrace.norm
  let K := max Kv 0
  have hK : 0 ≤ K := le_max_right _ _
  have hKbound (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
      |(1 / 2) * traceTimeDerivMetric (I := I) g t x| ≤ K :=
    (hKv ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC, hCbound⟩ := hg.exists_inner_time_deriv_bound isCompact_Icc hreg
  have hEnonneg (t : ℝ) : 0 ≤ energy t := integral_nonneg fun _ => sq_nonneg _
  have hDnonneg (t : ℝ) : 0 ≤ dirichlet t := integral_nonneg fun x =>
    metric_inner_self_nonneg (g t) x _
  have hEd (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivAt_sqEnergy_of_heat_potential hgd ht hu (hV t ht).continuous (hpde t ht)
  have hDd (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivAt_dirichletEnergy_of_heat_potential hgd ht hu (hV t ht) (hpde t ht)
  have hbounds (t : ℝ) (ht : t ∈ Ioo a b) (hpos : 0 < energy t) :
      (deriv dirichlet t * energy t - dirichlet t * deriv energy t) / (energy t) ^ 2 ≤
        (K + (C + K)) * (dirichlet t / energy t) + A ^ 2 / 2 ∧
      -(2 * (dirichlet t / energy t) + (2 * A + K)) * energy t ≤ deriv energy t := by
    let : IsFiniteMeasure (μ t) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
      intro x
      exact (hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨ht, mem_univ x⟩)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    let L := laplacian (LeviCivita (g t)) (g t) (u t)
    have hL := contMDiff_laplacian_leviCivita (g t) hs
    let U : C(M, ℝ) := ⟨u t, hs.continuous⟩
    let Z : C(M, ℝ) := ⟨fun x => -L x, hL.continuous.neg⟩
    let W : C(M, ℝ) := ⟨V t, (hV t ht).continuous⟩
    let R : C(M, ℝ) := ⟨fun x => -((1 / 2) * traceTimeDerivMetric (I := I) g t x),
      (continuous_const.mul
        (continuous_traceTimeDerivMetric hg (hreg (Ioo_subset_Icc_self ht)))).neg⟩
    have hgreen : dirichlet t = ∫ x, Z x * U x ∂μ t :=
      integral_normGradSqFun_eq_integral_neg_laplacian_mul (g t) hs
        (HasCompactSupport.of_compactSpace _)
    have hE' : HasDerivAt energy
        (-2 * dirichlet t + ∫ x, (2 * W x - R x) * (U x) ^ 2 ∂μ t) t := by
      simpa only [W, R, U, ContinuousMap.coe_mk, sub_neg_eq_add] using hEd t ht
    have hD' : HasDerivAt dirichlet
        (-2 * (∫ x, (Z x) ^ 2 ∂μ t) + 2 * (∫ x, Z x * (W x * U x) ∂μ t) +
          ∫ x, metricEnergyRemainder g u t x ∂μ t) t := by
      simpa only [Z, W, U, ContinuousMap.coe_mk, neg_sq] using hDd t ht
    have hiR : Integrable (metricEnergyRemainder g u t) (μ t) :=
      Continuous.integrable_of_hasCompactSupport
        (continuous_metricEnergyRemainder hg (hreg (Ioo_subset_Icc_self ht)) hs)
        (HasCompactSupport.of_compactSpace _)
    have hiD : Integrable (fun x => normGradSqFun (g t) (u t) x) (μ t) :=
      (normGradSqFun_continuous (g t) hs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hr : (∫ x, metricEnergyRemainder g u t x ∂μ t) ≤ (C + K) * dirichlet t := by
      rw [← integral_const_mul]
      exact integral_mono hiR (hiD.const_mul (C + K)) fun x =>
        metricEnergyRemainder_le g u (hCbound t (Ioo_subset_Icc_self ht))
          (fun x => (abs_le.mp (hKbound t (Ioo_subset_Icc_self ht) x)).2) x
    exact integral_frequency_bounds_with_remainder (μ t) U Z W R rfl hpos hgreen
      (hDnonneg t) hE' hD' hr hA (hAbound t (Ioo_subset_Icc_self ht))
      (fun x => by
        change -((1 / 2) * traceTimeDerivMetric (I := I) g t x) ≤ K
        linarith [(abs_le.mp (hKbound t (Ioo_subset_Icc_self ht) x)).1])
  have hEzero : ∀ t ∈ Icc a b, energy t = 0 := by
    apply eq_zero_of_terminal_zero_of_dirichlet_quotient_bounds hab
      (add_nonneg hK (add_nonneg hC hK)) (div_nonneg (sq_nonneg A) (by norm_num))
      hEcont hDcont (fun t _ => hEnonneg t) (fun t _ => hDnonneg t)
      (fun t ht => (hEd t ht).differentiableAt.hasDerivAt)
      (fun t ht => (hDd t ht).differentiableAt.hasDerivAt)
      (fun t ht hp => (hbounds t ht hp).1) (fun t ht hp => (hbounds t ht hp).2)
    simp only [energy, hterminal, zero_pow (by decide : 2 ≠ 0), integral_zero]
  intro t ht x
  let : IsFiniteMeasure (μ t) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  let : (μ t).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
  have hslice : Continuous (u t) := huc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hint : Integrable (fun x => (u t x) ^ 2) (μ t) :=
    (hslice.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u t x)) hint).mp (hEzero t ht)
  have hall := congrFun (Measure.eq_of_ae_eq hae (hslice.pow 2) continuous_const) x
  exact sq_eq_zero_iff.mp hall

/-- Scalar backward uniqueness on a closed evolving slab. The potential and
solution may have either sign. The metric collar used in the proof is constructed
from local smoothness; neither the solution nor its equation is extended. -/
theorem heat_potential_eq_zero_of_terminal_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    {u Q : ℝ → M → ℝ}
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo a b ×ˢ univ))
    (hQc : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (Icc a b ×ˢ univ))
    (hQ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x - Q t x * u t x) t)
    (hterminal : ∀ x, u b x = 0) : ∀ t ∈ Icc a b, ∀ x, u t x = 0 := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    intro t ht x
    have hta : t = a := le_antisymm ht.2 ht.1
    simpa only [hta] using hterminal x
  obtain ⟨ε, hε, G, hG, heq⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
      a b hab g hg
  let d := RealTimeInterval.openInterval (a - ε) (b + ε) a
    ⟨by linarith, by linarith⟩
  have hgd := metricFamilySmoothOn_of_contMDiffOn d G hG
  have hreg : Icc a b ⊆ d.regular := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply heat_potential_eq_zero_of_terminal_zero_on_regular_slab hgd hlt hreg
    huc hu hQc.neg (fun t ht => (hQ t ht).neg) ?_ hterminal
  intro t ht x
  simpa only [heq t (Ioo_subset_Icc_self ht), neg_mul, ← sub_eq_add_neg] using hpde t ht x

/-- Terminal evaluation is injective on the actual smooth solution class. -/
theorem heat_potential_eq_of_terminal_eq
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b)
    {u v Q : ℝ → M → ℝ}
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo a b ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (Ioo a b ×ˢ univ))
    (hQc : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (Icc a b ×ˢ univ))
    (hQ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x - Q t x * u t x) t)
    (hvpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x)
      (laplacian (LeviCivita (g t)) (g t) (v t) x - Q t x * v t x) t)
    (hterminal : ∀ x, u b x = v b x) : ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  have hdiff := heat_potential_eq_zero_of_terminal_zero hab hg (huc.sub hvc)
    (hu.sub hv) hQc hQ (u := fun t x => u t x - v t x)
  have hpd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x - v s x)
      (laplacian (LeviCivita (g t)) (g t) (fun y => u t y - v t y) x -
        Q t x * (u t x - v t x)) t := by
    intro t ht x
    have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
      intro y
      exact (hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨ht, mem_univ y⟩)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    have hvs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) := by
      intro y
      exact (hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨ht, mem_univ y⟩)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
    convert (hpde t ht x).sub (hvpde t ht x) using 1
    rw [laplacian_sub (LeviCivita (g t)) (g t)
      (fun y => hus.mdifferentiableAt (by simp))
      (fun y => hvs.mdifferentiableAt (by simp))
      ((gradientFun_smooth (g t) hus).mdifferentiableAt (by simp))
      ((gradientFun_smooth (g t) hvs).mdifferentiableAt (by simp))]
    ring
  exact fun t ht x => sub_eq_zero.mp (hdiff hpd (fun x => sub_eq_zero.mpr (hterminal x)) t ht x)

end DifferentialGeometry.Analysis.Parabolic
