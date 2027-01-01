/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CoordinateH1MetricTransport
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction

/-! # Completed coordinate localization: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Localization preserves the actual completed coordinates wherever the cutoff is one. -/
def coordinateH1LocalizationContract (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x,
    Real.sqrt (g.inner x (gradFun g ξ x) (gradFun g ξ x)) ≤ B) ∧
  ∀ (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g ξ x) (gradFun g ξ x)) ≤ B),
    let C := vectorL2GradientContraction g ξ ξ.contMDiff B hB hb
    (scalarH1ToL2 g).comp L = C.comp (TensorH1ComplToTensorL2 g 1 0) ∧
    ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (A : ℝ)
      (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A)
      (u : TensorH1Compl g 1 0) (v : TensorL2 1 0 g),
      TensorH1ComplToTensorL2 g 1 0 u = vectorL2Mul g χ hχ A hA ha v →
      (scalarH1ToL2 g (L u) =ᵐ[riemannianVolumeMeasure I M g]
        fun x => χ x * C v x) ∧
      ∀ (α : M) (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
        (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α),
        let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
        (∀ y ∈ O, χ (κ y) = 1) →
        chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g (L u))
          =ᵐ[volume.restrict O] fun y => C v (κ y)

open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier

private lemma coordinate_projection (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0)
    (hL : coordinateH1Realization g ξ L) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g ξ x) (gradFun g ξ x)) ≤ B) :
    (scalarH1ToL2 g).comp L =
      (vectorL2GradientContraction g ξ ξ.contMDiff B hB hb).comp
        (TensorH1ComplToTensorL2 g 1 0) := by
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_compactTangentTensorH1 g).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  change scalarH1ToL2 g
    (L (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) =
      vectorL2GradientContraction g ξ ξ.contMDiff B hB hb
        (TensorH1ComplToTensorL2 g 1 0
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
  rw [ TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    vectorL2GradientContraction_core]
  apply Lp.ext
  filter_upwards [hL U, (memLp_compactTangent_contraction g ξ ξ.contMDiff U).coeFn_toLp]
    with x hx hy
  rw [hx, hy, inner_gradFun]
  rfl

private lemma contraction_multiplier (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g ξ x) (gradFun g ξ x)) ≤ B)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A) :
    (vectorL2GradientContraction g ξ ξ.contMDiff B hB hb).comp
      (vectorL2Mul g χ hχ A hA ha) =
      (scalarLpMul g χ hχ A ha).comp
        (vectorL2GradientContraction g ξ ξ.contMDiff B hB hb) := by
  apply ContinuousLinearMap.ext
  intro v
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  simp only [ContinuousLinearMap.comp_apply, vectorL2Mul_core,
    vectorL2GradientContraction_core]
  apply Lp.ext
  have hm : scalarLpMul g χ hχ A ha
      ((memLp_compactTangent_contraction g ξ ξ.contMDiff U).toLp _) =ᵐ[
      riemannianVolumeMeasure I M g] fun x => χ x *
        (memLp_compactTangent_contraction g ξ ξ.contMDiff U).toLp _ x :=
    (mul_memLp g χ hχ A ha (Lp.memLp _)).coeFn_toLp
  filter_upwards [(memLp_compactTangent_contraction g ξ ξ.contMDiff
    (compactTangentMul χ hχ U)).coeFn_toLp,
    hm,
    (memLp_compactTangent_contraction g ξ ξ.contMDiff U).coeFn_toLp] with x hx hy hz
  rw [hx, hy, hz]
  change g.inner x (gradFun g ξ x) (χ x • U.val x) = _
  simp only [map_smul, smul_eq_mul]

/-- Completed coordinates commute with localization on the same physical carrier. -/
theorem coordinate_h1_localization (g : SmoothRiemannianMetric I M)
    (ξ : C^∞⟮I, M; ℝ⟯) (L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 0 0)
    (hc : HasCompactSupport ξ) (hL : coordinateH1Realization g ξ L) :
    coordinateH1LocalizationContract g ξ L := by
  obtain ⟨A₀, B₀, _hA₀, hB₀, _ha₀, hb₀⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport g ξ ξ.contMDiff hc
  refine ⟨⟨B₀, hB₀, hb₀⟩, ?_⟩
  intro B hB hb C
  have hp := coordinate_projection g ξ L hL B hB hb
  refine ⟨hp, ?_⟩
  intro χ hχ A hA ha u v hlocal
  have he : scalarH1ToL2 g (L u) = scalarLpMul g χ hχ A ha (C v) := by
    have hh := congrArg (fun R => R u) hp
    change scalarH1ToL2 g (L u) = C (TensorH1ComplToTensorL2 g 1 0 u) at hh
    rw [hh, hlocal]
    exact congrArg (fun R => R v) (contraction_multiplier g ξ B hB hb χ hχ A hA ha)
  have hae : scalarH1ToL2 g (L u) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => χ x * C v x := by
    rw [he]
    exact (mul_memLp g χ hχ A ha (Lp.memLp (C v))).coeFn_toLp
  refine ⟨hae, ?_⟩
  intro α O hO hOc hOs κ hone
  filter_upwards [chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
    (scalarH1ToL2 g (L u)), ae_chartInverse_of_ae g α hO.measurableSet hOc hOs hae,
    ae_restrict_mem hO.measurableSet] with y hy hh hyo
  exact hy.trans (hh.trans (by rw [hone y hyo, one_mul]))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
