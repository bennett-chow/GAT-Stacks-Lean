/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ParallelConeLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedCoefficients
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean

/-! # Isotropy of a flat cone under smooth marked annular metric comparisons

The functions need only be smooth and affine on each compact subset eventually.
Their values may differ by constants under changes of marking. The coefficient
bounds follow from convergence of the metric Gram matrices in the actual cover.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open BryantBlueprint.SphericalEnd
open scoped Manifold ContDiff Topology InnerProductSpace
namespace BryantOrbifold
local notation "I₄" => 𝓘(ℝ, V)
local notation "Dual" => V →L[ℝ] ℝ

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
private local instance : NormedAddCommGroup (Dual) := inferInstance
private local instance : NormedSpace ℝ (Dual) := inferInstance
private local instance : NormedAddCommGroup (Form) := inferInstance
private local instance : NormedSpace ℝ (Form) := inferInstance
private local instance : NormedAddCommGroup ((Dual) →L[ℝ] (Form)) := inferInstance
private local instance : NormedSpace ℝ ((Dual) →L[ℝ] (Form)) := inferInstance

private theorem derivative_of_affine_differential (g : SmoothRiemannianMetric I₄ V)
    (f : V → ℝ) (x : V) (hf : ContDiffAt ℝ ∞ f x) (hh : ∀ v w, hessFun g f x v w = 0) :
    fderiv ℝ (fderiv ℝ f) x = coordinateConnection g x (fderiv ℝ f x) := by
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis V).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis V).ext
  intro j
  have h := second_derivative_eq_hessian_plus_connection g f hf i j
  rw [hh ((chartModelBasis V) i) ((chartModelBasis V) j), zero_add] at h
  exact h

/-- If smooth marked metric comparisons to a punctured flat cone carry
single-valued affine heights with nowhere-zero differential, its freely acting
link group is trivial. There is no assumption about convergence at the vertex. -/
theorem subsingleton_cone_group_of_affine_metric_comparisons (G : Subgroup Orthogonal)
    (hfree : ∀ γ ∈ G, ∀ x : V, x ≠ 0 → γ x = x → γ = 1)
    (g : ℕ → SmoothRiemannianMetric I₄ V) (b : ℕ → V → ℝ)
    (hg : ∀ i j : Fin (Module.finrank ℝ V), MapCInfConvergenceOnCompacts ({0}ᶜ : Set V)
      (fun n => chartGramOnE (g n) 0 i j) (chartGramOnE (euclideanMetric (E := V)) 0 i j))
    (ha : ∀ K : Set V, IsCompact K → K ⊆ {0}ᶜ → ∀ᶠ n in atTop, ∀ x ∈ K,
      ContDiffAt ℝ ∞ (b n) x ∧ fderiv ℝ (b n) x ≠ 0 ∧ ∀ v w, hessFun (g n) (b n) x v w = 0)
    (hb : ∀ γ : G, ∀ x : V, x ≠ 0 → ∀ᶠ n in atTop, ∃ c : ℝ,
      (fun z => b n (γ.val z)) =ᶠ[𝓝 x] (fun z => b n z + c)) :
    Subsingleton G := by
  let J : Dual ≃ₗᵢ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm
  let W := fun n x => J (fderiv ℝ (b n) x)
  have hU : IsOpen ({0}ᶜ : Set V) := isClosed_singleton.isOpen_compl
  have hconn := (coordinate_metric_fields_converge g (euclideanMetric (E := V)) hU hg).2.2.2
  have hflat (x : V) : coordinateConnection (euclideanMetric (E := V)) x = 0 := by
    simp only [coordinateConnection, chartChristoffel_euclideanMetric, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero]
  apply subsingleton_cone_group_of_small_relative_derivatives (l := (atTop : Filter ℕ)) G hfree W
  · intro K hK hKU ε hε
    have hu := tendstoUniformlyOn_of_cPConvergence (hconn K hK hKU 0)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, ha K hK hKU] with n hL hloc
    intro x hx
    obtain ⟨hf, hn, hh⟩ := hloc x hx
    have hsmall : ‖coordinateConnection (g n) x‖ ≤ ε := by
      simpa only [hflat, dist_zero_left, dist_zero_right] using (hL x hx).le
    have hd := (hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
    have hW := J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
    refine ⟨fun h => hn (J.injective (h.trans J.map_zero.symm)), hW.differentiableAt, ?_⟩
    rw [show fderiv ℝ (W n) x = _ from hW.fderiv]
    change ‖J.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (b n)) x)‖ ≤ _
    rw [derivative_of_affine_differential (g n) (b n) x hf hh]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _))
    intro v
    change ‖J (coordinateConnection (g n) x (fderiv ℝ (b n) x) v)‖ ≤ ε * ‖J _‖ * ‖v‖
    rw [J.norm_map, J.norm_map]
    exact ((coordinateConnection (g n) x _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (((coordinateConnection (g n) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))) (norm_nonneg _))
  · intro γ x hx
    have hγx : γ.val x ≠ 0 := by simpa using hx
    filter_upwards [hb γ x hx, ha {γ.val x} isCompact_singleton (singleton_subset_iff.mpr hγx)]
      with n he hreg
    obtain ⟨c, he⟩ := he
    have hd := ((hreg _ (mem_singleton _)).1.differentiableAt (by simp))
    have hdiff := hd.hasFDerivAt.comp x
      γ.val.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have heq := he.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (b n ∘ γ.val) x = _ at heq
    rw [hdiff.fderiv, fderiv_add_const] at heq
    apply (InnerProductSpace.toDual ℝ V).injective
    ext v
    obtain ⟨w, rfl⟩ := γ.val.surjective v
    change ⟪J (fderiv ℝ (b n) (γ.val x)), γ.val w⟫_ℝ =
      ⟪γ.val (J (fderiv ℝ (b n) x)), γ.val w⟫_ℝ
    rw [γ.val.inner_map_map]
    calc _ = fderiv ℝ (b n) (γ.val x) (γ.val w) := InnerProductSpace.toDual_symm_apply
         _ = fderiv ℝ (b n) x w := DFunLike.congr_fun heq w
         _ = _ := InnerProductSpace.toDual_symm_apply.symm

end BryantOrbifold
