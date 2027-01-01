/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-!
# Continuity of the actual weighted Hessian/Ricci energy

Joint tensor continuity and weak continuity of the same actual conjugate
kernel measure supply time integrability on closed bands before the pole.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual exponentially weighted Hessian/Ricci energy is continuous on
any nondegenerate closed band before the pole, including the earliest face. -/
theorem integral_exp_kernelPotential_curvature_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (α : ℝ) :
    ContinuousOn (fun t => ∫ x, Real.exp (α * kernelPotential S.base.metric K t T p x) *
      (normSq0S (S.base.metric t) x 2
        (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x) +
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
      ∂conjugateKernelMeasure S.base.metric K T p t) (Icc s d) := by
  let f := fun t => kernelPotential S.base.metric K t T p
  have htime : Icc s d ⊆ Ico a T := fun _ ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc s d ⊆ Icc a b from fun _ ht => ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩)
    Subset.rfl)
  have hmetric := hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => metricRicciAt (S.base.metric t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono (prod_mono htime Subset.rfl)
  have hH := hessTensorAt_family_continuousOn S.base.metric (uniqueDiffOn_Icc hsd) hm f hf
  have hHnorm := continuous_normSq0S_family S.base.metric _ hmetric hH
  have hRnorm := continuous_normSq0S_family S.base.metric _ hmetric hRic
  have hsum : ContinuousOn (fun q : ℝ × M =>
      normSq0S (S.base.metric q.1) q.2 2 (hessTensorAt (S.base.metric q.1) (f q.1) q.2) +
        normSq0S (S.base.metric q.1) q.2 2 (metricRicciAt (S.base.metric q.1) q.2))
      (Icc s d ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let pull : {q : ℝ × M // q ∈ Icc s d ×ˢ (univ : Set M)} →
        {t : ℝ // t ∈ Icc s d} × M := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
    have hpull : Continuous pull :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun q => q.2.1)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have hsumsub := hHnorm.add hRnorm
    have hz := hsumsub.comp hpull
    exact hz
  have he : ContinuousOn (fun q : ℝ × M => Real.exp (α * f q.1 q.2)) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  let F : ℝ → M → ℝ := fun t x => Real.exp (α * f t x) *
    (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
  have hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) := he.mul hsum
  have hJ : Icc s d ⊆ Icc a T := fun _ ht => ⟨(htime ht).1, (htime ht).2.le⟩
  exact hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans hdT)) hTb p hJ F hF

end RicciFlow.Bamler.Entropy
