/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarStrainSize
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarUnitBounds

/-! # Simultaneous higher metric and strain estimates on the central sphere -/

noncomputable section
open Filter Metric Set Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Uniformly bound all metric jets through the prescribed order on the central level. -/
theorem polarGramModel_unit_jets (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (n : ℕ) :
    ∃ D ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ y : Cart, ‖y‖ = 1 → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (polarGramModel C R 0) y‖ ≤ D := by
  let S := sphere (0:Cart) 1
  have hS : IsCompact S := isCompact_sphere ..
  have hbound (j : Fin (n+1)) : ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ j (polarGramModel C R 0) y‖ ≤ B := by
    apply compact_bound_of_product_bounds hS
    intro y hy
    let L := (atTop : Filter ℝ) ×ˢ 𝓝 y
    have hy₁ : ‖y‖ = 1 := by simpa [S] using hy
    have h := polarGramModel_spatial_jets C hs he.curvature he.uniform_round he.angular_jets
      he.scalar_leading (tendsto_fst : Tendsto Prod.fst L atTop)
      (tendsto_const_nhds (x := (0:ℝ))) (tendsto_snd : Tendsto Prod.snd L (𝓝 y))
      (by norm_num) (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero)) n
    exact h.order (by omega : (j:ℕ) ≤ n)
  choose B hB using hbound
  refine ⟨∑ j, |B j|,Finset.sum_nonneg fun j _ => abs_nonneg _,?_⟩
  filter_upwards [Filter.eventually_all.mpr hB] with R hr y hy j hj
  let k : Fin (n+1) := ⟨j,by omega⟩
  apply (hr k y (by simpa [S] using hy)).trans
  exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j))
    (Finset.mem_univ k))

/-- The entire finite jet of the rescaled strain gains the half power needed after undoing
the scaling of the Hessian. -/
theorem polarRotationStrain_unit_jets (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : Cart →L[ℝ] Cart)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) (n : ℕ) :
    ∃ B > 0, ∀ᶠ R : ℝ in atTop, ∀ y : Cart, ‖y‖ = 1 → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun z => rotationStrainForm (polarGramModel C R 0) z A) y‖ ≤
        B * R^(-(1/2 : ℝ)) := by
  have hbound (j : Fin (n+1)) := C.polarRotationStrain_jet_strict hs he A hA
    (by norm_num : (1/2 : ℝ) < 65/128) (j:ℕ)
  choose d hd B hB H using hbound
  let D := ∑ j, B j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hB j
  refine ⟨D+1,by linarith,?_⟩
  filter_upwards [Filter.eventually_all.mpr H,eventually_ge_atTop (0:ℝ)] with R hr hR y hy j hj
  let k : Fin (n+1) := ⟨j,by omega⟩
  apply (hr k y (by simpa only [hy,sub_self,abs_zero] using hd k)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR _)
  exact (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ k)).trans (by linarith)

end BryantBlueprint.NormalEndChart
