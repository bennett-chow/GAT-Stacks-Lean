/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingErrorBounds
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientEnergy
import RicciFlow.Analysis.Calculus.MonotoneAverageDeviation

/-! # Interior gradient-energy bounds for actual strong coordinates

The diagonal integrated Gram error and exact Ricci-flow gradient dissipation
control each interior slice. No entropy, pointwise gradient, or Hessian
bound is supplied. This is the unweighted starting estimate in Bamler III
`Prop_properties_splitting_map`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each strong coordinate has nearly unit gradient energy at an interior
time. The explicit error uses the distance to each outer band endpoint. -/
theorem IsStrongSplittingMap.gradient_energy_bounds
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ r t : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (ht : t ∈ Ioo (splittingStart T δ r) (splittingEnd T δ r)) (i : Fin k) :
    let F := ∫ x, normGradSqFun (S.base.metric t) (y i t) x
      ∂conjugateKernelMeasure S.base.metric K T p t
    1 - δ * r ^ 2 / (splittingEnd T δ r - t) ≤ F ∧
      F ≤ 1 + δ * r ^ 2 / (t - splittingStart T δ r) := by
  let s := splittingStart T δ r
  let d := splittingEnd T δ r
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let G := fun t x => normGradSqFun (S.base.metric t) (y i t) x
  let F := fun t => ∫ x, G t x ∂ν t
  let A := fun t => ∫ x, |G t x - 1| ∂ν t
  have horder := splitting_time_order (T := T) hδ.1 hδ.2 hr
  have hsd : s < d := horder.1
  have hdT : d < T := horder.2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨ha.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed S.base.metric hmetric
      (hy.smooth i)).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (ha.trans_lt (hsd.trans hdT)) hTb p htime G hG
  have hAc : ContinuousOn A (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (ha.trans_lt (hsd.trans hdT)) hTb p htime
      (fun t x => |G t x - 1|) ((hG.sub continuousOn_const).abs)
  have hanti : AntitoneOn F (Icc s d) :=
    conjugate_heat_gradient_energy_antitoneOn S hS hK hg ha hdT hTb hflow hcarrier p
      (y i) (hy.smooth i) (fun t ht x =>
        (hy.heat i t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : |F t - 1| ≤ A t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi : Integrable (G t) (ν t) :=
      (continuousOn_univ.mp (hG.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : F t - 1 = ∫ x, G t x - 1 ∂ν t := by
      rw [integral_sub hi (integrable_const 1)]
      simp only [integral_const, probReal_univ, one_smul, F]
    rw [he]
    exact abs_integral_le_integral_abs
  have hbound : (∫ t in s..d, |F t - 1|) ≤ δ * r ^ 2 := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hsd.le
      (((hFc.sub continuousOn_const).abs).intervalIntegrable_of_Icc hsd.le)
      (hAc.intervalIntegrable_of_Icc hsd.le) hpoint
    have hgram := (hy.isWeakSplittingMap hδ.1 hδ.2 hr).gram_integral_le
      hK hg ha hTb hδ.1 hδ.2 hr i i
    have hA : (∫ t in s..d, A t) ≤ δ * r ^ 2 := by
      have hv (t : ℝ) (x : M) : gradientFun (S.base.metric t) (y i t) x =
          gradFun (S.base.metric t) (y i t) x := rfl
      simpa only [ite_true, A, G, ν, s, d, normGradSqFun, hv] using hgram
    exact hle.trans hA
  exact antitoneOn_bounds_of_integral_abs_le hanti hFc ht.1 ht.2 hbound

end RicciFlow.Bamler.Structure
