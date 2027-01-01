/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticIntegral

/-! # A final scalar bound implies unit-scale almost staticity

The Ricci energy and all earlier scalar means are derived, rather than
included among the inputs. This is the last analytic step in Bamler III,
`Prop_almost_static`; the two-pole argument supplying the final scalar
bound is a separate obligation.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise scalar lower bound and a final scalar-mean upper bound
suffice for all three unit-scale almost-static conditions. No soliton,
entropy, connectedness or positive-dimension assumption is needed. -/
theorem isAlmostStatic_unit_of_scalar_bounds
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular)
    (has : a ≤ splittingStart T ε 1) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T ε 1) T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (p : M)
    (hlower : ∀ t ∈ Icc (splittingStart T ε 1) (splittingEnd T ε 1), ∀ x,
      -ε ≤ metricScalarAt (S.base.metric t) x)
    (hupper : (∫ x, metricScalarAt (S.base.metric (splittingEnd T ε 1)) x
      ∂conjugateKernelMeasure S.base.metric K T p (splittingEnd T ε 1)) ≤ ε) :
    IsAlmostStatic S K T ε 1 p := by
  let u := splittingStart T ε 1
  let v := splittingEnd T ε 1
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  obtain ⟨huv, hvT⟩ := splitting_time_order (T := T) hε.1 hε.2 (by norm_num : (0 : ℝ) < 1)
  have hband : Icc u v ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl hvT.le).trans hcarrier
  have hFu : -ε ≤ F u := by
    let := hK.isProbabilityMeasure_conjugate has (huv.trans hvT).le hTb p
    have hi : Integrable (fun x => metricScalarAt (S.base.metric u) x)
        (conjugateKernelMeasure S.base.metric K T p u) :=
      (metricScalar_smooth (S.base.metric u)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono (integrable_const (-ε)) hi (hlower u ⟨le_rfl, huv.le⟩)
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hh
  have heq := (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
    has huv.le hvT.le hTb hband p).2
  have henergy : (∫ t in u..v, ∫ x,
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε := by
    change 2 * _ = F v - F u at heq
    change F v ≤ ε at hupper
    linarith only [heq, hFu, hupper]
  refine ⟨hε.1, hε.2, by norm_num, hcarrier, ?_, ?_, ?_⟩
  · rw [staticRicciEnergy_eq_ofReal_integral S hS hK hg hflow has hTb hband
      hε.1 hε.2 (by norm_num) p]
    simpa only [one_pow, one_mul] using ENNReal.ofReal_le_ofReal henergy
  · intro t ht
    have hh := integral_conjugate_scalar_mono S hS hflow hg hK (has.trans ht.1)
      ht.2 hvT.le hTb
      (fun z hz => hband ⟨ht.1.trans hz.1, hz.2⟩) p
    exact hh.trans hupper
  · intro t ht x
    simpa only [inv_one, one_pow, mul_one] using hlower t ht x

/-- For an almost-selfsimilar point at unit radius, only the final scalar
mean remains to prove almost staticity on the requested inner band. -/
theorem IsAlmostSelfsimilar.isAlmostStatic_unit_of_scalar_mean_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {a b T δ ε : ℝ} {K : KernelFunction M} {p : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular)
    (has : a ≤ splittingStart T δ 1) (hTb : T ≤ b)
    (hδε : δ ≤ ε) (hε : ε < 1)
    (hupper : (∫ x, metricScalarAt (S.base.metric (splittingEnd T ε 1)) x
      ∂conjugateKernelMeasure S.base.metric K T p (splittingEnd T ε 1)) ≤ ε) :
    IsAlmostStatic S K T ε 1 p := by
  have hm := h.mono hδε hε
  have hstart : splittingStart T δ 1 ≤ splittingStart T ε 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg (1 : ℝ))) T
  apply isAlmostStatic_unit_of_scalar_bounds S hS hK hg hflow (has.trans hstart) hTb
    hm.time_domain ⟨hm.epsilon_pos, hε⟩ p _ hupper
  intro t ht x
  simpa only [SolutionOn.family_metric, inv_one, one_pow, mul_one] using hm.scalar_lower t ht x

end RicciFlow.Bamler.Structure
