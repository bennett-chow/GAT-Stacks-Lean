/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricCutoffCriticalValue
import RicciFlow.VolumeDichotomy.ClosedOriginalSelectedAtlasShellFlux
import RicciFlow.VolumeDichotomy.ClosedRegularNashVariationPacking
/-! # The derivative of the actual inner radius cutoff on an original slice

The cutoff radius is compared with the radius in the quantitative covering
at a factor chosen once for the terminal window. No uniform heat-density
bound or condition on boundaries of chart images enters this estimate.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- In a bounded terminal window the ordinary mass of a bounded test
times the full gradient length of the inner cutoff is of order sqrt δ.
The constant and radius threshold precede the slice and test. -/
theorem original_inner_cutoff_gradient_length_cost
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let F := (P.originalOpenPairs none).flow
    let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time,z.time.2.1⟩,z.point⟩
    ∃ B : ℝ, 0 < B ∧ ∃ a : ℝ≥0, 0 < a ∧ ∀ δ : ℝ≥0, 0 < δ → δ < a → ∀ t : Iio h,
      let V := P.originalAtlasSliceDomain σ K t 4
      let g := (SliceManifold.metric F t 4).restrictOpen V
      ∀ [SigmaCompactSpace V] (f χ : V → ℝ) (Y D : ℝ),
        Continuous f → (∀ x, |f x| ≤ Y) → 0 ≤ Y →
        (∀ x ∈ support f, past (x.val : F.regularPart) ∈ closedPastPoleCoverWindow Q full p s A) →
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ → (∀ x, χ x ∈ Icc 0 1) →
        (∀ x, Real.sqrt (normGradSqFun g χ x) ≤ D / δ) → 0 ≤ D →
        (∀ j (y : (K j).lim.Carrier) (ht : (t : ℝ) ∈ (K j).lim.times) (x : V),
          (K j).lim.toSpaceTime (y,⟨t,ht⟩) = (x.val : F.regularPart).val →
          (P.originalAncientChartRadius σ (K j) t y ≤ δ → χ x = 0) ∧
          ((2 * δ : ℝ≥0) ≤ P.originalAncientChartRadius σ (K j) t y → χ x = 1)) →
        let shell (x : V) := |f x| * Real.sqrt (normGradSqFun g χ x)
        let μ := riemannianVolumeMeasure (𝓡 4) V g
        Integrable shell μ ∧ (∫ x, shell x ∂μ) ≤ (B * Y * D) * Real.sqrt δ := by
  intro F past
  obtain ⟨C,hC,c,hc,packing⟩ := P.original_selected_atlas_shell_flux full hH hdim hpole h17 hthree
    σ hσ stable K p s A
  let l : ℝ≥0 := 3 / c
  have hl : 0 < l := div_pos (by norm_num) hc
  have cancel : c * l = 3 := by dsimp only [l]; field_simp
  refine ⟨C * l * Real.sqrt l, by positivity, l⁻¹, inv_pos.mpr hl,?_⟩
  intro δ hδ small t V g inst f χ Y D sf height hY window sχ hχ grad hD level shell μ
  let r := l * δ
  have hr : 0 < r := mul_pos hl hδ
  have smallr : r < 1 := by
    simpa only [r, mul_inv_cancel₀ hl.ne'] using mul_lt_mul_of_pos_left small hl
  have cost := @packing r hr smallr t V inst shell (Y * D * l)
  have shellCont : Continuous shell := sf.abs.mul (normGradSqFun_contMDiff g sχ).continuous.sqrt
  have shellSize (x : V) : |shell x| ≤ (Y * D * l) / (r : ℝ) := by
    have nonneg : 0 ≤ shell x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg nonneg]
    have rhs : Y * (D / (δ : ℝ)) = (Y * D * l) / (r : ℝ) := by
      dsimp only [r]; push_cast
      field_simp [show (l : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hl).ne',
        show (δ : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hδ).ne']
    exact (mul_le_mul (height x) (grad x) (Real.sqrt_nonneg _) hY).trans_eq rhs
  have packed : Integrable shell μ ∧ |∫ x, shell x ∂μ| ≤ (Y * D * l * C) * Real.sqrt r := by
    apply cost shellCont (by positivity) (fun z _ => shellSize z)
    intro x hx
    have hb : f x ≠ 0 := fun eq => hx (by simp [shell,eq])
    have nz : χ x ≠ 0 := by
      intro eqn
      have minAt : IsLocalMin χ x := .of_forall fun y => by rw [eqn]; exact (hχ y).1
      have z := gradientFun_eq_zero_of_isLocalMin g minAt (sχ.mdifferentiableAt (by simp))
      exact hx (by rw [show shell x = |f x| * Real.sqrt (normGradSqFun g χ x) from rfl,
        closedCutoff_normGradSq_eq_zero g χ x z,Real.sqrt_zero,mul_zero])
    have no : χ x ≠ 1 := by
      intro eqn
      have maxAt : IsLocalMax χ x := .of_forall fun y => by rw [eqn]; exact (hχ y).2
      have z := gradientFun_eq_zero_of_isLocalMax g maxAt (sχ.mdifferentiableAt (by simp))
      exact hx (by rw [show shell x = |f x| * Real.sqrt (normGradSqFun g χ x) from rfl,
        closedCutoff_normGradSq_eq_zero g χ x z,Real.sqrt_zero,mul_zero])
    obtain ⟨i,h⟩ := mem_iUnion.mp x.property
    obtain ⟨ht,h⟩ := mem_iUnion.mp h
    obtain ⟨dim,y,hit⟩ := mem_iUnion.mp h
    have same : (K i).lim.toSpaceTime (y,⟨t,interior_subset ht⟩) = (SliceManifold.val x.val).val :=
      congrArg (fun z : SliceManifold F t 4 => (SliceManifold.val z).val) hit
    have lev := level i y (interior_subset ht) x same
    refine ⟨window x hb,i,y,?_⟩
    rw [SliceManifold.time_val x.val]
    refine ⟨interior_subset ht,same,
      (ENNReal.coe_pos.mpr hδ).trans (lt_of_not_ge fun lo => nz (lev.1 lo)),?_⟩
    have hi : P.originalAncientChartRadius σ (K i) t y < (2 * δ : ℝ≥0) :=
      lt_of_not_ge fun hi => no (lev.2 hi)
    apply hi.trans_le
    apply ENNReal.coe_le_coe.mpr
    rw [show c * r = 3 * δ by dsimp only [r]; rw [← mul_assoc, cancel]]
    exact mul_le_mul_of_nonneg_right (by norm_num) hδ.le
  refine ⟨packed.1, (le_abs_self _).trans (packed.2.trans_eq ?_)⟩
  dsimp only [r]
  rw [NNReal.coe_mul, Real.sqrt_mul l.coe_nonneg]
  ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
