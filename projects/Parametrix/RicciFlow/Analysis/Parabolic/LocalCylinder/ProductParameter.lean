/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ProductSliceDerivatives
import RicciFlow.Analysis.Calculus.Compactness.SpatialJetConvergence
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorCommutation

/-! # Actual parabolic equations with a separate spatial parameter -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Adding an independent spatial parameter and zero parameter directions leaves
the actual parabolic operator equal to the operator on each left slice. -/
theorem cylinderOperator_product_left
    (a b t : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E × F → ℝ) (x : E) (y : F) (hu : ContDiffAt ℝ 2 (u t) (x, y)) :
    cylinderOperator a b (fun i => (e i, (0 : F)))
      (fun s z => A s z.1) (fun s z => (drift s z.1, 0)) u t (x, y) =
      cylinderOperator a b e A drift (fun s z => u s (z, y)) t x := by
  unfold cylinderOperator
  rw [fderiv_left_slice_eq_comp_inl (hu.differentiableAt (by norm_num))]
  simp_rw [hessian_left_slice_apply hu]
  rfl

/-- For coefficients independent of a separate parameter, differentiating in a
fixed parameter direction commutes with the actual parabolic operator. The
later-time derivative remains within the original closed interval. -/
theorem cylinderOperator_parameter_directional
    {a b t : ℝ} (hab : a < b) {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E × F → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ (U ×ˢ V)))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) {y : F} (hy : y ∈ V)
    (hA : ∀ i j, DifferentiableAt ℝ (fun z => A t z i j) x)
    (hB : DifferentiableAt ℝ (drift t) x) (v : F) :
    cylinderOperator a b e A drift
      (fun s z => fderiv ℝ (fun w => u s (z, w)) y v) t x =
      fderiv ℝ (fun w => cylinderOperator a b e A drift
        (fun s z => u s (z, w)) t x) y v := by
  let D := fun s (z : E × F) => fderiv ℝ (u s) z (0, v)
  have hs : ContDiffOn ℝ ∞ (u t) (U ×ˢ V) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
  have hsat : ContDiffAt ℝ ∞ (u t) (x, y) :=
    hs.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)
  have hDs : ContDiffAt ℝ 2 (D t) (x, y) :=
    ((hsat.fderiv_right (m := 2) (by simp)).clm_apply contDiffAt_const)
  have hAlift (i j : ι) : DifferentiableAt ℝ
      (fun z : E × F => A t z.1 i j) (x, y) := by
    convert (hA i j).comp (x, y)
      (differentiableAt_fst (𝕜 := ℝ) (p := (x, y))) using 1
    rfl
  have hBlift : DifferentiableAt ℝ (fun z : E × F => (drift t z.1, (0 : F))) (x, y) :=
    (hB.comp (x, y) differentiableAt_fst).prodMk (differentiableAt_const (0 : F))
  have hc := cylinderOperator_directional_commutator hab (hU.prod hV)
    (fun i => (e i, (0 : F))) (fun s z => A s z.1)
    (fun s z => (drift s z.1, (0 : F))) u hu ht ⟨hx, hy⟩
    hAlift hBlift (0, v)
  have hAz (i j : ι) : fderiv ℝ (fun z : E × F => A t z.1 i j) (x, y) (0, v) = 0 := by
    have hh := ((hA i j).hasFDerivAt.comp (x, y)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))).fderiv
    change fderiv ℝ (fun z : E × F => A t z.1 i j) (x, y) = _ at hh
    rw [hh]
    simp
  have hBz : fderiv ℝ (fun z : E × F => (drift t z.1, (0 : F))) (x, y) (0, v) = 0 := by
    have hh := ((hB.hasFDerivAt.comp (x, y)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))).prodMk
        (hasFDerivAt_const (0 : F) (x, y))).fderiv
    change fderiv ℝ (fun z : E × F => (drift t z.1, (0 : F))) (x, y) = _ at hh
    rw [hh]
    simp
  simp only [hAz, hBz, zero_mul, Finset.sum_const_zero, map_zero, add_zero] at hc
  rw [cylinderOperator_product_left a b t e A drift D x y hDs] at hc
  have hD : ∀ s ∈ Icc a b, ∀ z ∈ U,
      D s (z, y) = fderiv ℝ (fun w => u s (z, w)) y v := by
    intro s hs z hz
    have hd : DifferentiableAt ℝ (u s) (z, y) :=
      ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun q hq => ⟨hs, hq⟩)).contDiffAt ((hU.prod hV).mem_nhds ⟨hz, hy⟩)).differentiableAt
        (by simp)
    rw [RicciFlow.Analysis.Compactness.fderiv_slice_eq_comp_inr hd]
    rfl
  rw [cylinderOperator_congr_on hU e A drift _ _ hD ht hx] at hc
  have hop : (fun z : E × F => cylinderOperator a b (fun i => (e i, (0 : F)))
      (fun s q => A s q.1) (fun s q => (drift s q.1, 0)) u t z) =ᶠ[𝓝 (x, y)]
      (fun z => cylinderOperator a b e A drift (fun s w => u s (w, z.2)) t z.1) := by
    filter_upwards [(hU.prod hV).mem_nhds ⟨hx, hy⟩] with z hz
    exact cylinderOperator_product_left a b t e A drift u z.1 z.2
      ((hs.contDiffAt ((hU.prod hV).mem_nhds hz)).of_le (by simp))
  rw [hop.fderiv_eq] at hc
  have hdiff : DifferentiableAt ℝ
      (fun z : E × F => cylinderOperator a b e A drift (fun s w => u s (w, z.2)) t z.1)
      (x, y) := by
    have hdt : ContDiffOn ℝ ∞
        (fun q : ℝ × (E × F) => derivWithin (fun s => u s q.2) (Icc a b) q.1)
        (Icc a b ×ˢ (U ×ˢ V)) := by
      simpa only [iteratedDerivWithin_one] using
        DifferentialGeometry.Analysis.time_iteratedDerivWithin_contDiffOn
          (uniqueDiffOn_Icc hab) (hU.prod hV) hu 1
    have htime : DifferentiableAt ℝ
        (fun z : E × F => derivWithin (fun s => u s z) (Icc a b) t) (x, y) :=
      ((hdt.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hz⟩)).contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)).differentiableAt
        (by simp)
    have hH (i j : ι) : DifferentiableAt ℝ
        (fun z => fderiv ℝ (fderiv ℝ (u t)) z (e i, (0 : F)) (e j, (0 : F))) (x, y) :=
      ((((hsat.fderiv_right (m := 2) (by simp)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt
          (by norm_num)
    have hdiffusion : DifferentiableAt ℝ
        (fun z : E × F => ∑ i, ∑ j, A t z.1 i j *
          fderiv ℝ (fderiv ℝ (u t)) z (e i, (0 : F)) (e j, (0 : F))) (x, y) :=
      DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (hAlift i j).fun_mul (hH i j)
    have hdrift : DifferentiableAt ℝ
        (fun z : E × F => fderiv ℝ (u t) z (drift t z.1, (0 : F))) (x, y) :=
      ((hsat.fderiv_right (m := 1) (by simp)).differentiableAt
      (by norm_num)).clm_apply
        ((hB.comp (x, y) differentiableAt_fst).prodMk (differentiableAt_const (0 : F)))
    exact ((htime.fun_sub hdiffusion).fun_sub hdrift).congr_of_eventuallyEq hop.symm
  rw [RicciFlow.Analysis.Compactness.fderiv_slice_eq_comp_inr hdiff]
  exact hc
end RicciFlow.Analysis.Parabolic.LocalCylinder
