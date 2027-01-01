/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.CutoffBounds
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density

/-! # Localization of the scalar elliptic estimate with a compact cutoff -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates
variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem coordinateDiv_flux_mul {U : Set E} (hU : IsOpen U) {a : I → I → E → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U) {u χ : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hχ : ContDiffOn ℝ ∞ χ U) {x : E} (hx : x ∈ U) :
    coordinateDiv (coordinateFlux a (fun y => χ y * u y)) x =
      χ x * coordinateDiv (coordinateFlux a u) x + u x * coordinateDiv (coordinateFlux a χ) x +
        ∑ i, (partialDeriv i χ x * coordinateFlux a u i x +
          partialDeriv i u x * coordinateFlux a χ i x) := by
  let Y := coordinateFlux a u
  let Z := coordinateFlux a χ
  have hdiff {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x} (hx : x ∈ U) :
      DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have heq i : EqOn (coordinateFlux a (fun y => χ y * u y) i)
      (fun y => χ y * Y i y + u y * Z i y) U := by
    intro y hy
    simp only [Y, Z, coordinateFlux, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_mul (hdiff hχ hy) (hdiff hu hy)]
    ring
  unfold coordinateDiv
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have HH := ((heq i).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  have hY := hdiff (contDiffOn_coordinateFlux hU ha hu i) hx
  have hZ := hdiff (contDiffOn_coordinateFlux hU ha hχ i) hx
  change fderiv ℝ _ x (modelBasis n i) = _
  rw [HH, fderiv_fun_add (f := fun y => χ y * Y i y) (g := fun y => u y * Z i y)
    ((hdiff hχ hx).mul hY) ((hdiff hu hx).mul hZ), add_apply]
  change partialDeriv i (fun y => χ y * Y i y) x + partialDeriv i (fun y => u y * Z i y) x = _
  rw [partialDeriv_mul (hdiff hχ hx) hY, partialDeriv_mul (hdiff hu hx) hZ]
  ring

theorem exists_holderOnWith_fderiv_of_scalarFluxBounds [NeZero (Module.finrank ℝ E)]
    {a : ℕ → I → I → E → ℝ} {u : ℕ → E → ℝ} {U : Set E} (hU : IsOpen U)
    {J K P B : ℝ} (hB : 0 ≤ B) (hb : ∀ s, ScalarFluxBounds (a s) (u s) U J K P B)
    (hu : BoundedScalarFamilyOn U u) {L : ℝ≥0} (hL : ∀ s i j, LipschitzOnWith L (a s i j) U)
    (hsymm : ∀ s, ∀ x ∈ U, ∀ i j, a s i j x = a s j i x)
    {V : Set E} (hV : IsCompact V) (hVU : V ⊆ U) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) :
    ∃ C, ∀ s, HolderOnWith C α (fderiv ℝ (u s)) V := by
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, hχV, hχU⟩ :=
    Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood hV hU hVU
  let v s (x : E) := χ x * u s x
  have hvs (s) : tsupport (v s) ⊆ tsupport χ := tsupport_mul_subset_left
  have hvc (s) : ContDiff ℝ ∞ (v s) :=
    (hχ.contDiffOn.mul (hb s).scalar_smooth).contDiff_of_tsupport_subset hU ((hvs s).trans hχU)
  have hχ' (i : I) : ContDiff ℝ ∞ (partialDeriv i χ) :=
    (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hBχ : BoundedScalarFamilyOn U (fun _ : ℕ => χ) :=
    boundedScalarFamilyOn_of_compact_support hχ.continuous hχc
  have hBχ' (i : I) : BoundedScalarFamilyOn U (fun _ : ℕ => partialDeriv i χ) :=
    boundedScalarFamilyOn_of_compact_support (hχ' i).continuous (hχc.fderiv_apply ..)
  have hBχ'' (i j : I) : BoundedScalarFamilyOn U (fun _ : ℕ => partialDeriv i (partialDeriv j χ)) :=
    boundedScalarFamilyOn_of_compact_support (((hχ' j).continuous_fderiv (by simp)).clm_apply
      continuous_const) ((hχc.fderiv_apply ..).fderiv_apply ..)
  have hBa i j : BoundedScalarFamilyOn U (fun s => a s i j) :=
    boundedScalarFamilyOn_of_le fun s x hx => (hb s).coefficient_bound x hx i j
  have hBa' i j k : BoundedScalarFamilyOn U (fun s => partialDeriv k (a s i j)) :=
    boundedScalarFamilyOn_of_le fun s x hx => abs_partial_le_modelBasis
      (norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) (hL s i j)) k
  have hBu' i : BoundedScalarFamilyOn U (fun s => partialDeriv i (u s)) :=
    boundedScalarFamilyOn_of_le fun s x hx => (hb s).gradient_bound x hx i
  have hBv (i : I) : BoundedScalarFamilyOn U (fun s => partialDeriv i (v s)) := by
    apply (((hBχ' i).mul hu).add (hBχ.mul (hBu' i))).congr
    intro s x hx
    dsimp only [v]
    rw [partialDeriv_mul (hχ.differentiable (by simp) x)
      (((hb s).scalar_smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  obtain ⟨D, hD⟩ := exists_norm_fderiv_bound_of_partials hBv
  have hDall s x : ‖fderiv ℝ (v s) x‖ ≤ D := by
    by_cases hx : x ∈ U
    · exact hD s x hx
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hχU (hvs s h))), norm_zero]
      exact D.coe_nonneg
  have hdivu : BoundedScalarFamilyOn U (fun s => coordinateDiv (coordinateFlux (a s) (u s))) :=
    boundedScalarFamilyOn_of_le fun s x hx => (hb s).divergence_bound x hx
  have hdivχ : BoundedScalarFamilyOn U (fun s => coordinateDiv (coordinateFlux (a s) χ)) := by
    apply ((boundedScalarFamilyOn_sum fun i => boundedScalarFamilyOn_sum fun j =>
      (hBa' i j i).mul (hBχ' j)).add (boundedScalarFamilyOn_sum fun i =>
        boundedScalarFamilyOn_sum fun j => (hBa i j).mul (hBχ'' i j))).congr
    exact fun s _ hx => (coordinateDiv_flux_eq hU (hb s).coefficient_smooth hχ.contDiffOn hx).symm
  have hdivv : BoundedScalarFamilyOn U (fun s => coordinateDiv (coordinateFlux (a s) (v s))) := by
    apply (((hBχ.mul hdivu).add (hu.mul hdivχ)).add (boundedScalarFamilyOn_sum fun i =>
      ((hBχ' i).mul (boundedScalarFamilyOn_sum fun j => (hBa i j).mul (hBu' j))).add
        ((hBu' i).mul (boundedScalarFamilyOn_sum fun j => (hBa i j).mul (hBχ' j))))).congr
    exact fun s _ hx => (coordinateDiv_flux_mul hU (hb s).coefficient_smooth
      (hb s).scalar_smooth hχ.contDiffOn hx).symm
  obtain ⟨P', hP'⟩ := hdivv
  obtain ⟨C, hC⟩ := exists_holder_fderiv_of_bounded_elliptic_divergence hU hχc hχU hvc hvs
    (fun s => (hb s).coefficient_smooth) hL hB (fun s => (hb s).coefficient_bound) hsymm
    (fun s => (hb s).coercive) hDall hP' hα hα'
  have heq s : EqOn (fderiv ℝ (v s)) (fderiv ℝ (u s)) V := by
    intro x hx
    have hne : thickening δ V ∈ 𝓝 x := isOpen_thickening.mem_nhds (self_subset_thickening hδ V hx)
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hne] with y hy
    simp only [v, hχV y (thickening_subset_cthickening _ _ hy), one_mul]
  refine ⟨C, fun s x hx y hy => ?_⟩
  simpa only [heq s hx, heq s hy] using (hC s).edist_le x y

end DifferentialGeometry.HarmonicRadius
