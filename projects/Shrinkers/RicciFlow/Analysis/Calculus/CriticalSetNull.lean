/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Inverse.FiniteScalarSubmersion
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Nullity of critical points with nonzero second derivative

At a critical point where the second derivative is nonzero, one component
of the first derivative is a regular defining function. Local submersion
coordinates and second countability give ambient volume zero. This concerns
critical points themselves and does not invoke Sard for their values.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis
variable {n : ℕ}
variable [MeasurableSpace (EuclideanSpace ℝ (Fin (n + 1)))]
  [BorelSpace (EuclideanSpace ℝ (Fin (n + 1)))]

/-- Near a regular point of a C1 scalar function, its zero fiber has zero
ambient Euclidean volume. The neighborhood is an actual open set. -/
theorem exists_open_zero_fiber_volume_zero
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ volume ({y | f y = 0} ∩ W) = 0 := by
  obtain ⟨e, hxe, heU, _, hei, heq, _⟩ :=
    exists_scalar_euclidean_coordinates_of_ne_zero (by norm_num : (1 : ℕ∞ω) ≠ 0)
      hf hU hx hdf
  refine ⟨e.source, e.open_source, hxe, heU, ?_⟩
  have hplane : volume {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} = 0 := by
    let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0
    apply Measure.addHaar_submodule volume L.ker
    intro he
    have hm : EuclideanSpace.single 0 (1 : ℝ) ∈ L.ker := by rw [he]; trivial
    simp [L] at hm
  have hnull : volume (e.target ∩ {y | y 0 = 0}) = 0 :=
    measure_mono_null inter_subset_right hplane
  have himage : volume (e.symm '' (e.target ∩ {y | y 0 = 0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume ((hei.differentiableOn (by norm_num)).mono inter_subset_left) hnull
  apply measure_mono_null _ himage
  intro y hy
  exact ⟨e y, ⟨e.map_source hy.2, (heq y).trans hy.1⟩, e.left_inv hy.2⟩

/-- For a C2 scalar function, critical points with nonzero ordinary second
derivative form a Lebesgue-null set. Degenerate critical points are retained
as a separate possibility and are not discarded using Sard. -/
theorem volume_critical_nonzero_secondDerivative_eq_zero
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hf : ContDiffOn ℝ 2 f U) (hU : IsOpen U) :
    volume {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0} = 0 := by
  classical
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨v, w, hvw⟩ : ∃ v w, fderiv ℝ (fderiv ℝ f) x v w ≠ 0 := by
    by_contra! hh
    apply hx.2.2
    ext v w
    exact hh v w
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hd := ((hg.differentiableOn (by norm_num) x hx.1).differentiableAt
    (hU.mem_nhds hx.1)).hasFDerivAt
  have hgw : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y w) U :=
    hg.clm_apply contDiffOn_const
  have hdu : fderiv ℝ (fun y => fderiv ℝ f y w) x ≠ 0 := by
    intro hz
    have he := congrArg (fun L => L v) (hd.clm_apply (hasFDerivAt_const w x)).fderiv
    simp only [hz, ContinuousLinearMap.comp_zero, zero_add, zero_apply,
      ContinuousLinearMap.flip_apply] at he
    exact hvw he.symm
  obtain ⟨W, hW, hxW, _, hnull⟩ := exists_open_zero_fiber_volume_zero hgw hU hx.1 hdu
  refine ⟨{y ∈ U | fderiv ℝ f y = 0 ∧ fderiv ℝ (fderiv ℝ f) y ≠ 0} ∩ W,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)), ?_⟩
  apply measure_mono_null _ hnull
  intro y hy
  refine ⟨?_, hy.2⟩
  change fderiv ℝ f y w = 0
  rw [hy.1.2.1, zero_apply]

end RicciFlow.Analysis
