/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.EndJetAlgebra
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PowerPinching

/-! # Covariant estimates for the Brendle deviation

The soliton equation bounds derivatives of the potential differential by derivatives of
Ricci. The tensor product estimates then give all higher derivatives of the deviation at
the initial parabolic scale. Middle-band interpolation recovers the quantitative gain at
the first derivative.
-/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

private theorem metric_scaleJets (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) :
    EndScaleJets g f (metricTensorField g) 0 := by
  apply endScaleJets_of_single
  intro j
  cases j with
  | zero =>
    refine ⟨2,by norm_num,Eventually.of_forall fun x => ?_⟩
    obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
    have h := normSq0S_metricTensor0S_eq_card g e _ (metricInverseInBasis_of_orthonormal g e he)
    have heq : metricTensorField g x = metricTensor0S g x := by
      apply tensor0SSpace_ext (I := I₄) 2 x fun vs => ?_
      rw [metricTensorField_apply,metricTensor0S_apply]
    change √(normSq0S g x 2 (metricTensorField g x)) ≤ _
    rw [heq,h]
    norm_num
  | succ n =>
    refine ⟨0,le_rfl,Eventually.of_forall fun x => ?_⟩
    unfold covariantJetSize
    rw [iterCov_metric_zero]
    change √(normSq0S g x (2+(n+1)) 0) ≤ _
    rw [(normSq0S_eq_zero_iff g x _ 0).mpr rfl,Real.sqrt_zero,zero_mul]

/-- All potential-scale covariant jets of the metric dual of the gradient are bounded. -/
theorem potentialDual_scaleJets (hs : PositiveSolitonChart g f)
    (hc : EndScaleJets g f (metricRicci g) 2) :
    EndScaleJets g f (metricDualOneForm g (gradG g f)) 0 := by
  let df := metricDualOneForm g (gradG g f)
  have heq : metricNabla0S g df = metricRicci g := by
    apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I₄) 2 x fun vs => ?_
    have hU : Fin.cons (vs 0) (fun _ : Fin 1 => vs 1) = vs := by funext i; fin_cases i <;> rfl
    have hV : vec2 (I := I₄) (vs 0) (vs 1) = vs := by funext i; fin_cases i <;> rfl
    have hh := hs.metricNabla_potentialDual x (vs 0) (vs 1)
    rw [hU,← metricRicciAt_apply_eq_ricciTensor,hV] at hh
    exact hh
  apply endScaleJets_of_single
  intro j
  cases j with
  | zero =>
    refine ⟨2,by norm_num,Eventually.of_forall fun x => ?_⟩
    obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
    have hX : g.inner x (gradFun g f x) (gradFun g f x) ≤ 1 := by
      linarith only [hs.hamilton x,hs.scalar_pos x]
    have hb := normSq0S_le_card_of_component_bound g x 1 e
      (metricInverseInBasis_of_orthonormal g e he) (df x) 1 zero_le_one (fun slots => by
        have hh := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
          (gradFun g f x) (e (slots 0))
        rw [he] at hh
        simp only [ite_true, mul_one] at hh
        apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        rw [sq_abs,one_pow,component0S_apply]
        have hslot : (fun i => e (slots i)) = fun _ : Fin 1 => e (slots 0) := by
          funext i; fin_cases i; rfl
        rw [hslot]
        change (g.inner x (gradFun g f x) (e (slots 0)))^2 ≤ 1
        exact hh.trans hX)
    change √(normSq0S g x 1 (df x)) ≤ _
    apply (Real.sqrt_le_sqrt hb).trans
    norm_num
  | succ n =>
    obtain ⟨K,hK,hK'⟩ := hc n
    refine ⟨K,hK,?_⟩
    filter_upwards [hK',tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx hfx
    let w := (√(f x))⁻¹
    have hw : 0 ≤ w := by dsimp only [w]; positivity
    have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (by
      exact (Real.one_le_sqrt).mpr hfx)
    rw [← covariantJetSize_derivative g df, heq]
    apply (hx n le_rfl).trans
    apply mul_le_mul_of_nonneg_left _ hK
    change w^(2+n) ≤ w^(0+(n+1))
    rw [show 2+n = (0+(n+1))+1 by omega,pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hw _) hw₁

/-- Every covariant jet of the deviation has its initial parabolic decay. -/
theorem brendleDeviation_scaleJets (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) :
    EndScaleJets g f (brendleDeviation g f) 2 := by
  have hR := endScaleJets_of_normSq C (hc.scalar_covariant_decay C)
  have hRc := endScaleJets_of_normSq C (hc.ricci_covariant_decay C)
  have hdf := potentialDual_scaleJets hs hRc
  have hP := (metric_scaleJets g f).sub (hdf.product hdf)
  rw [brendleDeviation_eq_tensor_product]
  exact (hRc.smul 3).sub (hR.product hP)

/-- The first interpolation of half-power pinching gives order seven fourths for the
gradient of the deviation on all high potential levels. -/
theorem brendleDeviation_gradient_of_half_power (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates)
    (h₀ : PotentialJetDecay g f (brendleDeviation g f) 0 (3 / 2)) :
    PotentialJetDecay g f (brendleDeviation g f) 1 (7 / 4) := by
  have h := C.brendleDeviation_scaleJets hs hc
  have h₂ := h.potentialJetDecay 2
  have h₃ := h.potentialJetDecay 3
  have hh := C.interpolate_potentialJetDecay hs _ 0 (by norm_num : 0 ≤ (3/2 : ℝ))
    (by norm_num : 0 ≤ (2 : ℝ)) (by norm_num : 0 ≤ (5/2 : ℝ)) (by norm_num) (by norm_num) h₀
    (by convert h₂ using 1; norm_num) (by convert h₃ using 1; norm_num)
  convert hh using 1; norm_num

/-- First derivative pinching on the marked spherical end. -/
theorem brendleDeviation_gradient_first [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    PotentialJetDecay g f (brendleDeviation g f) 1 (7 / 4) := by
  exact C.brendleDeviation_gradient_of_half_power hs he.curvature
    (C.brendleDeviation_half_power hs he hf)

end BryantBlueprint.NormalEndChart
