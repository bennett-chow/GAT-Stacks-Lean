/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmall
import RicciFlow.Bamler.MetricFlow.HeatHessianJointSmooth
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionStatement

/-! # The Hessian subsolution inequality from the evolution inequality of `|∇²u|²`

`HeatHessianSubsolutionStatement` (a child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmall`) says that for a Ricci flow
on a closed manifold and a smooth heat solution `u` on `[a, b]`, `|∇²u|²` is smooth on
`(a, b) × M` and `∂ₜ |∇²u|² ≤ Δ |∇²u|² + C |Rm| |∇²u|²` there. We take `C = 4`.

* Joint smoothness is `Bamler.StdParabolic.hessianJointSmoothOn` (proved), applied to `u` as a
  heat solution on the closed interval `[a, b]` (`isHeatOn_closed_of_hasDerivWithinAt`).
* The inequality is `Bamler.StdParabolic.HessianEvolutionStatement`
  (`□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²`), dropping `-2 |∇³u|² ≤ 0`. That statement is posed
  on windows `[0, T]` with a one-sided derivative; we time shift the flow and the solution by
  `a` to reach every `s ∈ (a, b)`, and identify the one-sided derivative with `deriv` from the
  joint smoothness of `|∇²u|²`.

## Main results

* `heatHessianSubsolution_of_evolution`: `HessianEvolutionStatement → HeatHessianSubsolution…`.
* `heatHessianSubsolution_of_identity`: the same from the exact evolution identity
  `HessianEvolutionIdentityStatement`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure Bamler.StdParabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat

universe u uE

/-- A time slice of a function jointly smooth on `J × M` is smooth. -/
theorem contMDiff_slice_of_contMDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {u : ℝ → M → ℝ} {J : Set ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u t) :=
  hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- A function jointly smooth on `[a, b] × M` with `∂ₜu = Δu` (one-sided at the ends) is a
heat solution on the closed interval `[a, b]` along the flow. -/
theorem isHeatOn_closed_of_hasDerivWithinAt {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {a b : ℝ} (hab : a < b) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s' => u s' x)
      (sliceLaplacian S.base.metric s (u s) x) (Icc a b) s) :
    IsHeatOn (RealTimeInterval.closed a b hab.le) (flowG S) u where
  jointSmooth := hu.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  jointCont := hu.continuousOn
  sliceSmooth _ ht := contMDiff_slice_of_contMDiffOn hu ht
  equation t ht x := by
    have ht' : t ∈ Ioo a b := ht
    have h := (hdu t (Ioo_subset_Icc_self ht') x).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rfl

end Bridge

/-- **The Hessian subsolution inequality**, with `C = 4`, from the evolution inequality
`□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` (`HessianEvolutionStatement`). -/
theorem heatHessianSubsolution_of_evolution (hEv : HessianEvolutionStatement.{u, uE}) :
    HeatHessianSubsolutionStatement.{u, uE} := by
  intro n
  refine ⟨4, by norm_num, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ D S hS _ a b hab _ hreg _ u hu hdu
  have hDu := isHeatOn_closed_of_hasDerivWithinAt S hab hu hdu
  have heq : ∀ s ∈ Icc a b, ∀ y, hessNormSq (S.base.metric s) (u s) y =
      hessFamilyNormSq S.base.metric u s y := by
    intro s hs y
    have hf := contMDiff_slice_of_contMDiffOn hu hs
    rw [hessNormSq_eq _ hf, hessianSec_eq_hessTensorAt _ hf]
    rfl
  have hJ := (hessianJointSmoothOn (I := 𝓘(ℝ, E)) (M := M)) D S hS _ u hDu
  have hsub : Ioo a b ⊆ D.regular ∩ (RealTimeInterval.closed a b hab.le).regular :=
    fun s hs => ⟨hreg hs, hs⟩
  refine ⟨?_, ?_⟩
  · exact (hJ.mono (prod_mono hsub subset_rfl)).congr
      (fun p hp => (heq p.1 (Ioo_subset_Icc_self hp.1) p.2).symm)
  intro s hs x
  have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
  set G : ℝ → ℝ := fun r => hessNormSq (S.base.metric r) (u r) x with hG
  have hopen : IsOpen ((D.regular ∩ (RealTimeInterval.closed a b hab.le).regular) ×ˢ
      (univ : Set M)) := (D.regular_isOpen.inter isOpen_Ioo).prod isOpen_univ
  have hGd : DifferentiableAt ℝ G s := by
    have hat := hJ.contMDiffAt
      (hopen.mem_nhds (show (s, x) ∈ _ from ⟨hsub hs, mem_univ x⟩))
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ G s :=
      hat.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
    exact mdifferentiableAt_iff_differentiableAt.mp (hc.mdifferentiableAt (by simp))
  have hderiv : deriv (fun s' => hessFamilyNormSq S.base.metric u s' x) s = deriv G s := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr using (heq r hr x).symm
  have hsa : s - a + a = s := by ring
  have hSt := isSolutionOn_timeShift hS a
  have hut := isHeatOn_timeShift hDu a
  have hev := hEv E M (D.timeShift a) (S.timeShift a) hSt _ _ hut (b - a) (s - a)
    (by linarith) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (by change s - a + a ∈ D.regular; rw [hsa]; exact hreg hs)
    (by change s - a + a ∈ Ioo a b; rw [hsa]; exact hs) x
  rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
    heatOperator_eq_laplacianAt] at hev
  have hev' : derivWithin (fun r => G (r + a)) (Icc 0 (b - a)) (s - a) -
      sliceLaplacian S.base.metric (s - a + a)
        (hessNormSq (S.base.metric (s - a + a)) (u (s - a + a))) x ≤
      -2 * hess3NormSq (S.base.metric (s - a + a)) (u (s - a + a)) x +
        4 * curvDerivNorm 0 (S.base.metric (s - a + a)) x *
          hessNormSq (S.base.metric (s - a + a)) (u (s - a + a)) x := hev
  have h1 : HasDerivAt G (deriv G s) (s - a + a) := by
    rw [hsa]
    exact hGd.hasDerivAt
  have hGs : HasDerivAt (fun r => G (r + a)) (deriv G s) (s - a) := h1.comp_add_const _ _
  rw [hGs.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (by linarith)) _
    ⟨by linarith [hs.1], by linarith [hs.2]⟩), hsa] at hev'
  have hfun : hessNormSq (S.base.metric s) (u s) = hessFamilyNormSq S.base.metric u s :=
    funext (heq s hs')
  have hcurv : curvDerivNorm 0 (S.base.metric s) x =
      Real.sqrt (normSq0S (S.base.metric s) x 4 (S.base.rm04 s x)) := rfl
  rw [hfun, hcurv] at hev'
  rw [hderiv]
  have h3 := hess3NormSq_nonneg (S.base.metric s) (u s) x
  linarith

/-- **The Hessian subsolution inequality**, with `C = 4`, from the exact evolution identity
of `|∇²u|²` (`HessianEvolutionIdentityStatement`). -/
theorem heatHessianSubsolution_of_identity
    (hId : HessianEvolutionIdentityStatement.{u, uE}) :
    HeatHessianSubsolutionStatement.{u, uE} :=
  heatHessianSubsolution_of_evolution (hessianEvolutionStatement_of_identity hId)

end RicciFlow.Analysis.Heat
