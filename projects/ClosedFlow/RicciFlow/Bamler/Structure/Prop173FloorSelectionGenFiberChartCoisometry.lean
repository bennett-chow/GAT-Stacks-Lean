/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.FiberChartGraphParamGen

/-! # Normalizing an almost coisometric derivative to an exact coisometry

Linear algebra for the fiber chart (`Prop173FloorSelectionGenFiberChart`). The source
(`Lem_almost_eucl_slice_loc`) only gives that the Gram matrix of the scalars `y'` is close to
the identity; the graph parametrization needs an exact coisometry. Instead of
Gram–Schmidt with quantitative bounds, we change the scalars by an invertible matrix: if
`T : V → W` has `‖u‖ ≤ 2 ‖T* u‖`, there is an injective `Mx : W → W` with `‖Mx‖ ≤ 2` such
that `Mx ∘ T` is a coisometry. Replacing `y'` by `Mx y'` does not change the zero set.

Construction: `S = T*` is injective; `N = ι ∘ S` with `ι : range S ≃ₗᵢ W` is invertible with
`‖N u‖ = ‖S u‖`, and `Mx = (N⁻¹)*`, so `(Mx T)* = S N⁻¹` is an isometry.
-/

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open RicciFlow.Analysis.Manifold.Coarea.FiberChartGraphParamGen

namespace RicciFlow.Bamler.Structure

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A lower bound for `T*` from test vectors: if for every `u` some `v` has
`‖v‖² ≤ ⟪u, T v⟫` and `‖u‖² ≤ 4 ⟪u, T v⟫`, then `‖u‖ ≤ 2 ‖T* u‖`. -/
theorem fiberChart_norm_le_two_adjoint (T : V →L[ℝ] W)
    (h : ∀ u : W, ∃ v : V, ‖v‖ ^ 2 ≤ ⟪u, T v⟫ ∧ ‖u‖ ^ 2 ≤ 4 * ⟪u, T v⟫) (u : W) :
    ‖u‖ ≤ 2 * ‖ContinuousLinearMap.adjoint T u‖ := by
  obtain ⟨v, h1, h2⟩ := h u
  set a := ⟪u, T v⟫ with ha
  have hadj : a = ⟪ContinuousLinearMap.adjoint T u, v⟫ :=
    (ContinuousLinearMap.adjoint_inner_left T v u).symm
  have hcs : a ≤ ‖ContinuousLinearMap.adjoint T u‖ * ‖v‖ := by
    rw [hadj]
    exact real_inner_le_norm _ _
  have hv0 := norm_nonneg v
  have hs0 := norm_nonneg (ContinuousLinearMap.adjoint T u)
  have hvS : ‖v‖ ≤ ‖ContinuousLinearMap.adjoint T u‖ := by nlinarith
  have haS : a ≤ ‖ContinuousLinearMap.adjoint T u‖ ^ 2 := by nlinarith
  have hsq : ‖u‖ ^ 2 ≤ (2 * ‖ContinuousLinearMap.adjoint T u‖) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Normalizing to a coisometry.** If `‖u‖ ≤ 2 ‖T* u‖` for all `u`, some injective
`Mx : W → W` with `‖Mx‖ ≤ 2` makes `Mx ∘ T` a coisometry. -/
theorem fiberChart_exists_coisometry_normalizer (T : V →L[ℝ] W)
    (hT : ∀ u : W, ‖u‖ ≤ 2 * ‖ContinuousLinearMap.adjoint T u‖) :
    ∃ Mx : W →L[ℝ] W, ‖Mx‖ ≤ 2 ∧ Function.Injective Mx ∧
      ∀ u, ‖ContinuousLinearMap.adjoint (Mx ∘L T) u‖ = ‖u‖ := by
  set S : W →L[ℝ] V := ContinuousLinearMap.adjoint T with hSdef
  have hSinj : Function.Injective S := by
    intro a b hab
    have h := hT (a - b)
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let R := LinearMap.range (S : W →ₗ[ℝ] V)
  have hR : Module.finrank ℝ R = Module.finrank ℝ W :=
    LinearMap.finrank_range_of_inj hSinj
  let bR : OrthonormalBasis (Fin (Module.finrank ℝ R)) ℝ R := stdOrthonormalBasis ℝ R
  let bW : OrthonormalBasis (Fin (Module.finrank ℝ R)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hR.symm)
  let ι : R ≃ₗᵢ[ℝ] W := bR.repr.trans bW.repr.symm
  have hmem : ∀ u, S u ∈ R := fun u => LinearMap.mem_range_self _ u
  let N : W →L[ℝ] W := (ι.toContinuousLinearEquiv : R →L[ℝ] W) ∘L S.codRestrict R hmem
  have hN : ∀ u, ‖N u‖ = ‖S u‖ := by
    intro u
    change ‖ι (S.codRestrict R hmem u)‖ = _
    rw [LinearIsometryEquiv.norm_map]
    rfl
  obtain ⟨Ne, hNe⟩ := exists_equiv_of_lower_bound_gen
    rfl N (by norm_num : (0 : ℝ) < 1 / 2) (fun u => by rw [hN]; linarith [hT u])
  have hNe' : ∀ u, ‖S (Ne.symm u)‖ = ‖u‖ := by
    intro u
    rw [← hN]
    have : N (Ne.symm u) = u := by
      rw [← hNe, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [this]
  let Mx : W →L[ℝ] W := ContinuousLinearMap.adjoint (Ne.symm : W →L[ℝ] W)
  refine ⟨Mx, ?_, ?_, ?_⟩
  · have hn : ‖Mx‖ = ‖(Ne.symm : W →L[ℝ] W)‖ := LinearIsometryEquiv.norm_map _ _
    rw [hn]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    have h := hT (Ne.symm u)
    rw [hNe'] at h
    simpa using h
  · intro a b hab
    have h0 : Mx (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hin : ⟪Mx (a - b), Ne (a - b)⟫ = ⟪a - b, a - b⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [h0, inner_zero_left] at hin
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hin.symm)
  · intro u
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact hNe' u

end RicciFlow.Bamler.Structure
