/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.PhysicalPairing
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.HomBundleLeibniz

/-! SOURCE proof candidates: the actual Hom-bundle connection differentiates the
physical coefficient. The native Leibniz rule is reused rather than made a hypothesis. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance modelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual physical coefficient bundled as a fiber CLM. -/
def covCoefficientCLM (h g : SmoothRiemannianMetric I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := covCoefficient h g x
      map_add' := covCoefficient_add h g x
      map_smul' := covCoefficient_smul h g x }
/-- No auxiliary matrix acts on the fiber. -/
theorem covCoefficientCLM_apply (h g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x →L[ℝ] ℝ) : covCoefficientCLM h g x a = covCoefficient h g x a := rfl

/-- Native smoothness of the complete coefficient, obtained by its action on sections. -/
theorem covCoefficientCLM_smooth (h g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) x
        (covCoefficientCLM h g x)) := by
  apply Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E →L[ℝ] ℝ) (V₁ := fun x => TangentSpace I x →L[ℝ] ℝ)
    (F₂ := E →L[ℝ] ℝ) (V₂ := fun x => TangentSpace I x →L[ℝ] ℝ)
  intro a
  exact smooth_covAction h g a a.contMDiff

/-- The coefficient derivative is the actual Hom connection induced by the fixed
reference cotangent Levi-Civita connection; it is not an unspecified bounded tensor. -/
def coefficientNabla (ref h g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  HomConnection.homBundleCovariantDerivative I M
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (cotangentCov (LeviCivita ref)) (cotangentCov (LeviCivita ref))
    (covCoefficientCLM h g) x v

/-- Leibniz for the true physical coefficient and actual cotangent derivative. -/
theorem covAction_leibniz (ref h g : SmoothRiemannianMetric I M)
    (a : CovectorField I M) (ha : CovSmooth a) (x : M) (v : TangentSpace I x) :
    (cotangentCov (LeviCivita ref)).toFun (covAction h g a) x v =
      coefficientNabla ref h g x v (a x) +
      covCoefficient h g x ((cotangentCov (LeviCivita ref)).toFun a x v) := by
  exact HomConnection.cov_V_toFun_pairedSection_apply I M
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (cotangentCov (LeviCivita ref)) (cotangentCov (LeviCivita ref))
    ((covCoefficientCLM_smooth h g).contMDiffAt.mdifferentiableAt (by simp))
    (ha.contMDiffAt.mdifferentiableAt (by simp)) v

omit [T2Space M] [SigmaCompactSpace M] in
/-- Elementary norm-square inequality in the actual physical cotangent metric. -/
theorem covPair_add_le_twice (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x →L[ℝ] ℝ) :
    covPair g x (a + b) (a + b) ≤ 2 * (covPair g x a a + covPair g x b b) := by
  have hnon := covPair_nonneg g x (a - b)
  simp only [covPair_eq_sharp] at hnon ⊢
  change 0 ≤ g.inner x ((metricFlatMap g x).symm (a.toLinearMap - b.toLinearMap))
    ((metricFlatMap g x).symm (a.toLinearMap - b.toLinearMap)) at hnon
  change g.inner x ((metricFlatMap g x).symm (a.toLinearMap + b.toLinearMap))
    ((metricFlatMap g x).symm (a.toLinearMap + b.toLinearMap)) ≤ _
  simp only [metricSharp, map_add, map_sub, _root_.add_apply, _root_.sub_apply] at hnon ⊢
  nlinarith

/-- The derivative estimate is obtained by summing the actual Leibniz rule over the
same native orthonormal frame. Compact uniform bounds for the displayed B and ∇B
are still geometric obligations; they are not premises in CompactCoefficientContract. -/
theorem covectorGradient_product_bound
    (ref h g : SmoothRiemannianMetric I M) (a : CovectorField I M) (ha : CovSmooth a)
    (x : M) (C0 C1 : ℝ)
    (hB : ∀ b, covPair ref x (covCoefficient h g x b) (covCoefficient h g x b) ≤
      C0 ^ 2 * covPair ref x b b)
    (hDB : ∀ (i : Fin (Module.finrank ℝ E)) b,
      covPair ref x
        (coefficientNabla ref h g x (smoothOrthoFrame ref x i x) b)
        (coefficientNabla ref h g x (smoothOrthoFrame ref x i x) b) ≤
      C1 ^ 2 * covPair ref x b b) :
    covectorGradient ref (covAction h g a) (covAction h g a) x ≤
      2 * (Module.finrank ℝ E) * C1 ^ 2 * covPair ref x (a x) (a x) +
        2 * C0 ^ 2 * covectorGradient ref a a x := by
  unfold covectorGradient
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ E),
        2 * (C1 ^ 2 * covPair ref x (a x) (a x) +
          C0 ^ 2 * covPair ref x
            ((cotangentCov (LeviCivita ref)).toFun a x (smoothOrthoFrame ref x i x))
            ((cotangentCov (LeviCivita ref)).toFun a x (smoothOrthoFrame ref x i x))) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [covAction_leibniz ref h g a ha x (smoothOrthoFrame ref x i x)]
      exact (covPair_add_le_twice ref x _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hDB i (a x)) (hB _)) (by norm_num))
    _ = _ := by
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
end Pro.MovingMass
