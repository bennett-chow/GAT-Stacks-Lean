/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Construction
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Naturality
public import DifferentialGeometry.Geometry.Curvature.ScalarPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.PullbackScale
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Equivalence of `HasBryantBlowUp` with blow-up to any fixed Bryant soliton flow

This file proves that the existential Bryant soliton blow-up predicate
`DifferentialGeometry.RicciFlow.HasBryantBlowUp` (`BlowUp.lean`) is equivalent to blowing up to
the fixed constructed Bryant soliton `(bryantMetric, bryantPotential)` (`Construction.lean`), to any
fixed positive rescaling `scaleMetric c hc bryantMetric`, or more generally to ANY fixed pair
`(h₀, f₀)` satisfying `IsBryantSoliton h₀ f₀`.

This resolves the discrepancy between existential quantification in `HasBryantBlowUp` and the fixed
Bryant flow `g_B` in `paper/generic-type-i.tex`, Section 1, lines 107–108.

Main results (in namespace `DifferentialGeometry.RicciFlow`):
* `ricciTensor_pos_of_isBryantSoliton`: positive definiteness of `Ric_h` on every Bryant soliton.
* `steadyFlowVectorField_homothety`, `steadyFlowMap_homothety`, `steadyFlow_homothety`:
  uniqueness of the soliton gradient and homothety equivariance of `steadyFlow`.
* `metricComparisonOn_pullback_homothety`: transport of `MetricComparisonOn` under a model
  homothety `Φ` combined with parabolic time/metric rescaling by `c > 0`.
* `HasBryantBlowUpTo`, `HasFixedBryantBlowUp`: fixed-soliton blow-up predicates.
* `hasBryantBlowUp_iff_hasBryantBlowUpTo`, `hasBryantBlowUp_iff_hasFixedBryantBlowUp`,
  `hasBryantBlowUp_iff_hasFixedRescaledBryantBlowUp`: unconditional equivalences.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology Pointwise
open DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.RicciFlow

universe u

section PositiveRicci

private theorem exists_orthonormalBasis_fin_three_of_unit
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) (x : BryantSpace)
    (u : TangentSpace 𝓘(ℝ, BryantSpace) x) (hu : h.inner x u u = 1) :
    ∃ B : Fin 3 → TangentSpace 𝓘(ℝ, BryantSpace) x,
      B 0 = u ∧ ∀ i j : Fin 3, h.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  let D := (tangentMetricData (I := 𝓘(ℝ, BryantSpace)) h x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, BryantSpace) x) := D.toCore
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, BryantSpace) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace 𝓘(ℝ, BryantSpace) x) _ _ _
      D.toCore
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, BryantSpace) x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace 𝓘(ℝ, BryantSpace) x) _ _ _ D.toCore.toCore
  have hg : ∀ a b : TangentSpace 𝓘(ℝ, BryantSpace) x, h.inner x a b = Inner.inner ℝ a b := by
    intro a b
    rw [← TangentMetricData.inner_eq (tangentMetricData (I := 𝓘(ℝ, BryantSpace)) h x) a b]
    exact (MetricFiberData.toCore_inner D a b).symm
  have hcard : Module.finrank ℝ (TangentSpace 𝓘(ℝ, BryantSpace) x) = Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin
  let vv : Fin 3 → TangentSpace 𝓘(ℝ, BryantSpace) x := ![u, 0, 0]
  let s : Set (Fin 3) := {0}
  have hvON : Orthonormal ℝ (s.domRestrict vv) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      obtain rfl : i = 0 := hi
      change ‖u‖ = 1
      rw [norm_eq_sqrt_real_inner, ← hg u u, hu, Real.sqrt_one]
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      obtain rfl : i = 0 := hi
      obtain rfl : j = 0 := hj
      exact absurd rfl hij
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hcard hvON
  refine ⟨fun i => b i, ?_, ?_⟩
  · have h0 := hb 0 (by simp [s])
    simpa [vv] using h0
  · intro i j
    rw [hg (b i) (b j), b.inner_eq_ite i j]

/-- Every Bryant steady gradient Ricci soliton has strictly positive Ricci curvature. -/
theorem ricciTensor_pos_of_isBryantSoliton
    {h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    {f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hB : IsBryantSoliton h f) (x : BryantSpace)
    (v : TangentSpace 𝓘(ℝ, BryantSpace) x) (hv : v ≠ 0) :
    0 < DifferentialGeometry.Geometry.Curvature.ricciTensor
      (I := 𝓘(ℝ, BryantSpace)) h x v v := by
  have hvv : 0 < h.inner x v v := h.pos x v hv
  let r : ℝ := Real.sqrt (h.inner x v v)
  have hr : 0 < r := Real.sqrt_pos.mpr hvv
  let u : TangentSpace 𝓘(ℝ, BryantSpace) x := r⁻¹ • v
  have huu : h.inner x u u = 1 := by
    simp only [u, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  obtain ⟨B3, hB3_0, hB3_ON⟩ := exists_orthonormalBasis_fin_three_of_unit h x u huu
  have hdim : Module.finrank ℝ BryantSpace = 3 := finrank_euclideanSpace_fin
  let B : Fin (Module.finrank ℝ BryantSpace) → TangentSpace 𝓘(ℝ, BryantSpace) x :=
    fun i => B3 (Fin.cast hdim i)
  have hB0 : B ⟨0, by omega⟩ = u := by simpa [B] using hB3_0
  have hBON : ∀ i j : Fin (Module.finrank ℝ BryantSpace),
      h.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    dsimp only [B]
    rw [hB3_ON]
    simp [Fin.ext_iff]
  have hpos_u : 0 < ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x u u := by
    rw [← hB0, ricciTensor_eq_orthonormal_trace (I := 𝓘(ℝ, BryantSpace)) h x
      (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) B hBON]
    have hterm : ∀ i : Fin (Module.finrank ℝ BryantSpace),
        h.inner x (riemannOp (leviCivitaConnection (I := 𝓘(ℝ, BryantSpace)) h) x
            (B i) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩)) (B i) =
          metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
            (B i) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B i) :=
      fun i => (h.symm x _ _).trans
        (eq_inner_riem h x (B i) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B i)).symm
    simp_rw [hterm]
    have hdiag0 : metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
        (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) = 0 := by
      have ha := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule h x)).1
        (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩)
      change metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
          (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) =
        -metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
          (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) at ha
      linarith
    have hoff : ∀ i : Fin (Module.finrank ℝ BryantSpace), i ≠ ⟨0, by omega⟩ →
        0 < metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
          (B i) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B i) := by
      intro i hi
      have hden : 0 < sectionalCurvatureDenominator (I := 𝓘(ℝ, BryantSpace)) h x
          (B i) (B ⟨0, by omega⟩) := by
        rw [sectionalCurvatureDenominator_def, hBON i i, hBON ⟨0, by omega⟩ ⟨0, by omega⟩,
          hBON i ⟨0, by omega⟩, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hi]
        norm_num
      have hli : LinearIndependent ℝ ![B i, B ⟨0, by omega⟩] :=
        linearIndependent_pair_of_sectionalCurvatureDenominator_pos h x
          (B i) (B ⟨0, by omega⟩) hden
      have hsec := bryantSoliton_posCurv h f hB x (B i) (B ⟨0, by omega⟩) hli
      rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal h x
        (B i) (B ⟨0, by omega⟩)
        (by rw [hBON i i, ite_eq_left rfl])
        (by rw [hBON ⟨0, by omega⟩ ⟨0, by omega⟩, ite_eq_left rfl])
        (by rw [hBON i ⟨0, by omega⟩, ite_eq_right hi])] at hsec
      exact hsec
    have hsum_cast :
        (∑ i : Fin (Module.finrank ℝ BryantSpace),
          metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
            (B i) (B ⟨0, by omega⟩) (B ⟨0, by omega⟩) (B i)) =
        ∑ i : Fin 3, metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
          (B3 i) (B3 0) (B3 0) (B3 i) := by
      refine Fintype.sum_equiv (finCongr hdim) _ _ fun i => ?_
      simp [B, Fin.cast]
    rw [hsum_cast, Fin.sum_univ_three]
    have h0 : metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
        (B3 0) (B3 0) (B3 0) (B3 0) = 0 := by simpa [B] using hdiag0
    have h1 : 0 < metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
        (B3 1) (B3 0) (B3 0) (B3 1) := by
      simpa [B] using hoff ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have h2 : 0 < metricRm04StandardAt (I := 𝓘(ℝ, BryantSpace)) h x
        (B3 2) (B3 0) (B3 0) (B3 2) := by
      simpa [B] using hoff ⟨2, by omega⟩ (by simp [Fin.ext_iff])
    rw [h0, zero_add]
    exact add_pos h1 h2
  have hv_eq : v = r • u := by simp [u, smul_smul, hr.ne']
  have hsmul1 : ∀ (a : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, BryantSpace) x),
      ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x (a • w₁) w₂ =
        a * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x w₁ w₂ :=
    fun a w₁ w₂ => by rw [map_smul, smul_apply, smul_eq_mul]
  have hsmul2 : ∀ (a : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, BryantSpace) x),
      ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x w₁ (a • w₂) =
        a * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x w₁ w₂ :=
    fun a w₁ w₂ => by rw [map_smul, smul_eq_mul]
  have hscal : ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x v v =
      r ^ 2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x u u := by
    calc ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x v v
        = ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x (r • u) (r • u) := by
          conv_lhs => rw [hv_eq]
      _ = r * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x (r • u) u := hsmul2 r (r • u) u
      _ = r * (r * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x u u) := by rw [hsmul1 r u u]
      _ = r ^ 2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x u u := by ring
  rw [hscal]
  exact mul_pos (sq_pos_of_pos hr) hpos_u

end PositiveRicci

section HomothetyEquivariance

private theorem ricciTensor_sub_left
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace) (x : BryantSpace)
    (a b c : TangentSpace 𝓘(ℝ, BryantSpace) x) :
    ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x (a - b) c =
      ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x a c -
        ricciTensor (I := 𝓘(ℝ, BryantSpace)) h x b c := by
  simp [map_sub]

/-- Under a homothety `Φ^* h' = c • h` (`c > 0`) between two Bryant solitons `(h, f)` and
`(h', f')`, the canonical steady-flow vector field `-grad f` transforms by
`Φ_* (steadyFlowVectorField h f y) = c • steadyFlowVectorField h' f' (Φ y)`. -/
theorem steadyFlowVectorField_homothety
    {h h' : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    {f f' : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hB : IsBryantSoliton h f) (hB' : IsBryantSoliton h' f')
    {c : ℝ} (hc : 0 < c)
    (Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace)
    (hΦ : Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) h' Φ =
      scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc h)
    (y : BryantSpace) :
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y
        (steadyFlowVectorField (I := 𝓘(ℝ, BryantSpace)) h f y) =
      c • steadyFlowVectorField (I := 𝓘(ℝ, BryantSpace)) h' f' (Φ y) := by
  let u : TangentSpace 𝓘(ℝ, BryantSpace) y :=
    mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ.symm : BryantSpace → BryantSpace) (Φ y)
      (gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' (Φ y))
  have hΦu : mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y u =
      gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' (Φ y) := by
    exact Diffeomorph.mfderiv_self_symm (I := 𝓘(ℝ, BryantSpace)) Φ y
      (gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' (Φ y))
  have hscal_eq : (fun b : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h' (Φ b)) =
      fun b : BryantSpace => c⁻¹ * metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b := by
    funext b
    have h1 := metricScalarAt_pullback_scaleMetricCross (I := 𝓘(ℝ, BryantSpace))
      (J := 𝓘(ℝ, BryantSpace)) h' Φ 1 zero_lt_one b
    have hpb : Diffeomorph.pullbackMetricCross (scaleMetric 1 zero_lt_one h') Φ =
        Diffeomorph.pullbackMetric h' Φ := by
      apply SmoothRiemannianMetric.ext_inner
      intro z v w
      rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, one_mul,
        Diffeomorph.pullbackMetric_inner]
    rw [hpb, hΦ, metricScalarAt_scaleMetric, div_one] at h1
    exact h1.symm
  have hric_eq : ∀ v : TangentSpace 𝓘(ℝ, BryantSpace) y,
      ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y (gradFun (I := 𝓘(ℝ, BryantSpace)) h f y) v =
        ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y (c • u) v := by
    intro v
    have hL := isSteadyGradientRicciSoliton_differential_scalar
      (I := 𝓘(ℝ, BryantSpace)) hB.1 y v
    rw [differential1FormFun_apply_eq_mvfderiv] at hL
    have hR := isSteadyGradientRicciSoliton_differential_scalar
      (I := 𝓘(ℝ, BryantSpace)) hB'.1 (Φ y)
      (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v)
    rw [differential1FormFun_apply_eq_mvfderiv] at hR
    have hpb_ric : ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y u v =
        ricciTensor (I := 𝓘(ℝ, BryantSpace)) h' (Φ y)
          (gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' (Φ y))
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v) := by
      have h1 : ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y u v =
          ricciTensor (I := 𝓘(ℝ, BryantSpace)) (scaleMetric c hc h) y u v := by
        simp [ricciTensor_apply, ricciEndo, lcConn_scaleMetric]
      rw [h1, ← hΦ, Curvature.ricciTensor_pullback, hΦu]
    have hscal_smooth : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞
        (fun b : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) :=
      metricScalar_smooth (I := 𝓘(ℝ, BryantSpace)) h
    have hscal'_smooth : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ) ∞
        (fun b : BryantSpace => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h' b) :=
      metricScalar_smooth (I := 𝓘(ℝ, BryantSpace)) h'
    have hmd_R' : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ)
        (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h' b) (Φ y) :=
      (hscal'_smooth (Φ y)).mdifferentiableAt (by simp)
    have hmd_Φ : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ : BryantSpace → BryantSpace) y :=
      Φ.contMDiff.mdifferentiableAt (by simp)
    have hmd_R : MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ)
        (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y :=
      (hscal_smooth y).mdifferentiableAt (by simp)
    have hcomp : mvfderiv (I := 𝓘(ℝ, BryantSpace))
        (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h' b) (Φ y)
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v) =
        mvfderiv (I := 𝓘(ℝ, BryantSpace))
          (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h' (Φ b)) y v := by
      simpa only [Function.comp_def] using
        (mvfderiv_comp_apply y hmd_R' hmd_Φ v).symm
    have hsmul_dR : mvfderiv (I := 𝓘(ℝ, BryantSpace))
        (fun b => c⁻¹ * metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v =
        c⁻¹ * mvfderiv (I := 𝓘(ℝ, BryantSpace))
          (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v := by
      have hfd : HasMFDerivAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ)
          (fun b => c⁻¹ * metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y
          (c⁻¹ • mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, ℝ)
            (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y) :=
        hmd_R.hasMFDerivAt.const_smul c⁻¹
      exact congrArg (fun L : TangentSpace 𝓘(ℝ, BryantSpace) y →L[ℝ] ℝ => L v) hfd.mfderiv
    rw [hcomp, hscal_eq, hsmul_dR] at hR
    have h2 : -2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y (c • u) v =
        c * (-2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y u v) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hcancel : c * (c⁻¹ * mvfderiv (I := 𝓘(ℝ, BryantSpace))
        (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v) =
        mvfderiv (I := 𝓘(ℝ, BryantSpace))
          (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v := by
      field_simp [hc.ne']
    have h1 : -2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y (c • u) v =
        mvfderiv (I := 𝓘(ℝ, BryantSpace))
          (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v := by
      calc -2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y (c • u) v
          = c * (-2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y u v) := h2
        _ = c * (-2 * ricciTensor (I := 𝓘(ℝ, BryantSpace)) h' (Φ y)
              (gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' (Φ y))
              (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
                (Φ : BryantSpace → BryantSpace) y v)) := by rw [hpb_ric]
        _ = c * (c⁻¹ * mvfderiv (I := 𝓘(ℝ, BryantSpace))
              (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v) := by rw [← hR]
        _ = mvfderiv (I := 𝓘(ℝ, BryantSpace))
              (fun b => metricScalarAt (I := 𝓘(ℝ, BryantSpace)) h b) y v := hcancel
    linarith [hL, h1]
  have hgrad_eq : gradFun (I := 𝓘(ℝ, BryantSpace)) h f y = c • u := by
    by_contra hne
    have hpos := ricciTensor_pos_of_isBryantSoliton hB y
      (gradFun (I := 𝓘(ℝ, BryantSpace)) h f y - c • u) (sub_ne_zero.mpr hne)
    have hzero : ricciTensor (I := 𝓘(ℝ, BryantSpace)) h y
        (gradFun (I := 𝓘(ℝ, BryantSpace)) h f y - c • u)
        (gradFun (I := 𝓘(ℝ, BryantSpace)) h f y - c • u) = 0 := by
      rw [ricciTensor_sub_left, hric_eq, sub_self]
    linarith
  unfold steadyFlowVectorField
  rw [map_neg, hgrad_eq, map_smul, hΦu, smul_neg]

/-- Under a homothety `Φ^* h' = c • h` (`c > 0`) between two Bryant solitons, the canonical
steady flow maps intertwine via
`Φ (steadyFlowMap h f hB.1 s y) = steadyFlowMap h' f' hB'.1 (c * s) (Φ y)`. -/
theorem steadyFlowMap_homothety
    {h h' : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    {f f' : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hB : IsBryantSoliton h f) (hB' : IsBryantSoliton h' f')
    {c : ℝ} (hc : 0 < c)
    (Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace)
    (hΦ : Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) h' Φ =
      scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc h)
    (s : ℝ) (y : BryantSpace) :
    Φ (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h f hB.1 s y) =
      steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * s) (Φ y) := by
  let γ₁ : ℝ → BryantSpace :=
    fun t => Φ (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h f hB.1 t y)
  let γ₂ : ℝ → BryantSpace :=
    fun t => steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * t) (Φ y)
  let V : (z : BryantSpace) → TangentSpace 𝓘(ℝ, BryantSpace) z :=
    fun z => c • steadyFlowVectorField (I := 𝓘(ℝ, BryantSpace)) h' f' z
  have hV_smooth : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace).tangent 1
      (fun z : BryantSpace => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) := by
    have hgrad : ContMDiff 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace).tangent ∞
        (fun z : BryantSpace => (⟨z, gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' z⟩ :
          TangentBundle 𝓘(ℝ, BryantSpace) BryantSpace)) :=
      gradFun_contMDiff_total (I := 𝓘(ℝ, BryantSpace)) h' f'.contMDiff
    have hgrad_cd : ContDiff ℝ ∞
        (fun z : BryantSpace => gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' z) :=
      contMDiff_vectorSpace_iff_contDiff.mp hgrad
    have hV_cd : ContDiff ℝ ∞ (fun z : BryantSpace => V z) := by
      have hfun : (fun z : BryantSpace => V z) =
          fun z : BryantSpace => (-c) • gradFun (I := 𝓘(ℝ, BryantSpace)) h' f' z := by
        funext z
        simp [V, steadyFlowVectorField, smul_neg, neg_smul]
      rw [hfun]
      exact (contDiff_const (c := (-c : ℝ))).smul hgrad_cd
    exact (contMDiff_vectorSpace_iff_contDiff.mpr hV_cd).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : ℕ∞ω))
  have hγ₁ : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) γ₁ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ₁ t))) := by
    intro t
    have hflow := steadyFlowMap_hasMFDerivAt (I := 𝓘(ℝ, BryantSpace)) h f hB.1 t y
    have hΦ_der : HasMFDerivAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
        (Φ : BryantSpace → BryantSpace)
        (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h f hB.1 t y)
        (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace)
          (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h f hB.1 t y)) :=
      (Φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hΦ_der.comp t hflow
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    change mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace)
        (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h f hB.1 t y)
        (r • steadyFlowVectorField (I := 𝓘(ℝ, BryantSpace)) h f
          (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h f hB.1 t y)) =
      r • V (γ₁ t)
    rw [map_smul, steadyFlowVectorField_homothety hB hB' hc Φ hΦ]
  have hγ₂ : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, BryantSpace) γ₂ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ₂ t))) := by
    intro t
    have hflow := steadyFlowMap_hasMFDerivAt (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * t) (Φ y)
    have hmul : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => c * r) t
        (ContinuousLinearMap.toSpanSingleton ℝ (c * 1)) :=
      ((hasDerivAt_id t).const_mul c).hasFDerivAt.hasMFDerivAt
    have hcomp := hflow.comp t hmul
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    change (r * (c * 1)) •
        steadyFlowVectorField (I := 𝓘(ℝ, BryantSpace)) h' f'
          (steadyFlowMap (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * t) (Φ y)) =
      r • V (γ₂ t)
    simp only [mul_one, V, γ₂, smul_smul, mul_comm]
  have hinit : γ₁ 0 = γ₂ 0 := by
    simp [γ₁, γ₂, steadyFlowMap_zero]
  let a : ℝ := min 0 s - 1
  let b : ℝ := max 0 s + 1
  have h0_mem : (0 : ℝ) ∈ Ioo a b :=
    ⟨by linarith [min_le_left 0 s], by linarith [le_max_left 0 s]⟩
  have hs_mem : s ∈ Ioo a b :=
    ⟨by linarith [min_le_right 0 s], by linarith [le_max_right 0 s]⟩
  have hγ₁_on : IsMIntegralCurveOn γ₁ V (Ioo a b) := fun t _ => (hγ₁ t).hasMFDerivWithinAt
  have hγ₂_on : IsMIntegralCurveOn γ₂ V (Ioo a b) := fun t _ => (hγ₂ t).hasMFDerivWithinAt
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff h0_mem
    (fun t _ => BoundarylessManifold.isInteriorPoint) hV_smooth hγ₁_on hγ₂_on hinit hs_mem

/-- Under a homothety `Φ^* h' = c • h` (`c > 0`) between two Bryant solitons, the canonical
steady flows satisfy
`Φ^* (steadyFlow h' f' hB'.1 (c * s)) = scaleMetric c hc (steadyFlow h f hB.1 s)`. -/
theorem steadyFlow_homothety
    {h h' : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    {f f' : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯}
    (hB : IsBryantSoliton h f) (hB' : IsBryantSoliton h' f')
    {c : ℝ} (hc : 0 < c)
    (Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace)
    (hΦ : Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) h' Φ =
      scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc h)
    (s : ℝ) :
    Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace))
        (steadyFlow (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * s)) Φ =
      scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc
        (steadyFlow (I := 𝓘(ℝ, BryantSpace)) h f hB.1 s) := by
  rw [steadyFlow_eq_pullback, steadyFlow_eq_pullback, Diffeomorph.pullbackMetric_trans]
  have hscale_pb : scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc
      (Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) h
        (steadyFlowDiffeomorph (I := 𝓘(ℝ, BryantSpace)) h f hB.1 s)) =
      Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace))
        (scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc h)
        (steadyFlowDiffeomorph (I := 𝓘(ℝ, BryantSpace)) h f hB.1 s) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp [scaleMetric_inner, Diffeomorph.pullbackMetric_inner]
  rw [hscale_pb, ← hΦ, Diffeomorph.pullbackMetric_trans]
  have hd_eq :
      Φ.trans (steadyFlowDiffeomorph (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * s)) =
        (steadyFlowDiffeomorph (I := 𝓘(ℝ, BryantSpace)) h f hB.1 s).trans Φ := by
    refine Diffeomorph.ext fun y => ?_
    change (steadyFlowDiffeomorph (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * s)) (Φ y) =
      Φ ((steadyFlowDiffeomorph (I := 𝓘(ℝ, BryantSpace)) h f hB.1 s) y)
    rw [steadyFlowDiffeomorph_apply, steadyFlowDiffeomorph_apply]
    exact (steadyFlowMap_homothety hB hB' hc Φ hΦ s y).symm
  rw [hd_eq]

end HomothetyEquivariance

section MetricComparisonTransportPublic

/-- The underlying map of `Φ.toPartialDiffeomorph` agrees with `Φ`. -/
theorem diffeo_toPartialDiffeomorph_apply
    (Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace)
    (y : BryantSpace) :
    Φ.toPartialDiffeomorph y = Φ y := by
  simp [Diffeomorph.toPartialDiffeomorph]

/-- Transport of a `MetricComparisonOn` witness under a model homothety `Φ` and parabolic
time/metric rescaling by `c > 0`, without requiring extra time-differentiability hypotheses on
the jets. -/
def metricComparisonOn_pullback_homothety
    {M : Type u} [TopologicalSpace M] [ChartedSpace BryantSpace M]
    [IsManifold 𝓘(ℝ, BryantSpace) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {h h' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace}
    {g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) M}
    {φ' : PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞}
    {K K' : Set BryantSpace} {A A' : ℝ} {k : ℕ} {η η' c : ℝ}
    (hc : 0 < c)
    (Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace)
    (hh : ∀ s : ℝ,
      Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) (h' (c * s)) Φ =
        scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc (h s))
    (hK_map : MapsTo (Φ : BryantSpace → BryantSpace) K K')
    (hK_src : K' ⊆ φ'.source)
    (hA : A' = c * A)
    (hη_pos : 0 < η)
    (hη' : η' ≤ η / (max 1 (Real.sqrt c)) ^ k)
    (C : MetricComparisonOn h' g' (φ' : BryantSpace → M) K' (Icc (-A') 0) k η') :
    MetricComparisonOn h
      (fun s => scaleMetric (I := 𝓘(ℝ, BryantSpace)) c⁻¹ (inv_pos.mpr hc) (g' (c * s)))
      ((Φ.toPartialDiffeomorph.trans φ' :
        PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞) :
        BryantSpace → M)
      K (Icc (-A) 0) k η := by
  let Ψ : PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞ :=
    Φ.toPartialDiffeomorph.trans φ'
  have h1_le : (1 : ℝ) ≤ (max 1 (Real.sqrt c)) ^ k := one_le_pow₀ (le_max_left _ _)
  have hη'_le : η' ≤ η := by
    have hdiv : η / (max 1 (Real.sqrt c)) ^ k ≤ η :=
      div_le_self hη_pos.le h1_le
    exact hη'.trans hdiv
  have hΦ_diff : ∀ y : BryantSpace, MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (Φ : BryantSpace → BryantSpace) y :=
    fun y => Φ.contMDiff.mdifferentiableAt (by simp)
  have hφ'_diff : ∀ y ∈ K, MDifferentiableAt 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
      (φ' : BryantSpace → M) (Φ y) := by
    intro y hy
    exact (φ'.contMDiffOn_toFun (Φ y) (hK_src (hK_map hy))).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt (φ'.open_source.mem_nhds (hK_src (hK_map hy)))
  have hΨ_eq : (Ψ : BryantSpace → M) = fun y => φ' (Φ y) := by
    funext y
    change φ' (Φ.toPartialDiffeomorph y) = φ' (Φ y)
    rw [diffeo_toPartialDiffeomorph_apply]
  refine
    { pullback := fun s => c⁻¹ • pullbackTensor02FieldCross Φ (C.pullback (c * s))
      pullback_eq := ?_
      jet := fun b s => (c⁻¹ * c ^ b) • pullbackTensor02FieldCross Φ (C.jet b (c * s))
      jet_zero := ?_
      jet_succ := ?_
      equivalence := ?_
      close := ?_ }
  · intro s y hy v
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
      pullbackTensor02FieldCross_apply, C.pullback_eq (c * s) (Φ y) (hK_map hy),
      scaleMetric_inner]
    have hchain : ∀ q : Fin 2,
        mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Ψ : BryantSpace → M) y (v q) =
          mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (φ' : BryantSpace → M) (Φ y)
            (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y
              (v q)) := by
      intro q
      rw [hΨ_eq]
      exact mfderiv_comp_apply y (hφ'_diff y hy) (hΦ_diff y) (v q)
    rw [hchain 0, hchain 1, hΨ_eq]
  · intro s y v
    simp only [pow_zero, mul_one, ContMDiffSection.coe_smul, Pi.smul_apply,
      Tensor0SSpace.smul_apply, smul_eq_mul, pullbackTensor02FieldCross_apply,
      C.jet_zero (c * s) (Φ y)]
    have hinner : (h s).inner y (v 0) (v 1) =
        c⁻¹ * (h' (c * s)).inner (Φ y)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
            (Φ : BryantSpace → BryantSpace) y (v 0))
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
            (Φ : BryantSpace → BryantSpace) y (v 1)) := by
      have hpb := congrArg (fun m : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace =>
        m.inner y (v 0) (v 1)) (hh s)
      rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner] at hpb
      rw [hpb]
      field_simp [hc.ne']
    rw [hinner]
    ring
  · intro b s hs y hy v
    have hcs : c * s ∈ Icc (-A') 0 := by
      rw [hA]
      refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hc.le hs.2⟩
      nlinarith [hs.1, hc]
    have hsmul_set : c • Icc (-A) 0 = Icc (-A') 0 := by
      have him := (OrderIso.mulLeft₀ c hc).image_Icc (-A) 0
      change (fun x => c * x) '' Icc (-A) 0 = Icc (c * (-A)) (c * 0) at him
      rw [← image_smul]
      simp_rw [smul_eq_mul]
      rw [him, hA]
      congr 1 <;> ring
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
      pullbackTensor02FieldCross_apply]
    change (c⁻¹ * c ^ (b + 1)) * C.jet (b + 1) (c * s) (Φ y)
        (fun q => mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ : BryantSpace → BryantSpace) y (v q)) =
      derivWithin (fun a : ℝ => (c⁻¹ * c ^ b) • C.jet b (c * a) (Φ y)
        (fun q => mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ : BryantSpace → BryantSpace) y (v q))) (Icc (-A) 0) s
    rw [derivWithin_fun_const_smul_field]
    have hcomp := derivWithin_comp_mul_left c
      (fun r : ℝ => C.jet b r (Φ y)
        (fun q => mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
          (Φ : BryantSpace → BryantSpace) y (v q)))
      (Icc (-A) 0) s
    simp only [smul_eq_mul] at hcomp
    rw [hcomp, hsmul_set, ← C.jet_succ b (c * s) hcs (Φ y) (hK_map hy)]
    rw [pow_succ]
    ring
  · intro s hs y hy v
    have hcs : c * s ∈ Icc (-A') 0 := by
      rw [hA]
      exact ⟨by nlinarith [hs.1, hc], mul_nonpos_of_nonneg_of_nonpos hc.le hs.2⟩
    have heq := C.equivalence (c * s) hcs (Φ y) (hK_map hy)
      (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v)
    have hinner : (h s).inner y v v =
        c⁻¹ * (h' (c * s)).inner (Φ y)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v)
          (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v) := by
      have hpb := congrArg (fun m : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace =>
        m.inner y v v) (hh s)
      rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner] at hpb
      rw [hpb]
      field_simp [hc.ne']
    have hlo := mul_le_mul_of_nonneg_left heq.1 (inv_pos.mpr hc).le
    have hhi := mul_le_mul_of_nonneg_left heq.2 (inv_pos.mpr hc).le
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
      pullbackTensor02FieldCross_apply]
    have hv_nn : 0 ≤ (h s).inner y v v := by
      by_cases hv0 : v = 0
      · subst hv0; simp
      · exact ((h s).pos y v hv0).le
    have hlo' : (1 - η') * (h s).inner y v v ≤
        c⁻¹ * C.pullback (c * s) (Φ y) (fun _ =>
          mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v) := by
      calc (1 - η') * (h s).inner y v v
          = c⁻¹ * ((1 - η') * (h' (c * s)).inner (Φ y)
              (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
                (Φ : BryantSpace → BryantSpace) y v)
              (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
                (Φ : BryantSpace → BryantSpace) y v)) := by
            rw [hinner]; ring
        _ ≤ _ := hlo
    have hhi' : c⁻¹ * C.pullback (c * s) (Φ y) (fun _ =>
          mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v) ≤
        (1 + η') * (h s).inner y v v := by
      calc c⁻¹ * C.pullback (c * s) (Φ y) (fun _ =>
            mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) (Φ : BryantSpace → BryantSpace) y v)
          ≤ c⁻¹ * ((1 + η') * (h' (c * s)).inner (Φ y)
              (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
                (Φ : BryantSpace → BryantSpace) y v)
              (mfderiv 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace)
                (Φ : BryantSpace → BryantSpace) y v)) := hhi
        _ = (1 + η') * (h s).inner y v v := by rw [hinner]; ring
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hv_nn) hlo'
    · exact le_trans hhi' (mul_le_mul_of_nonneg_right (by linarith) hv_nn)
  · intro a b hab s hs y hy
    have hcs : c * s ∈ Icc (-A') 0 := by
      rw [hA]
      exact ⟨by nlinarith [hs.1, hc], mul_nonpos_of_nonneg_of_nonpos hc.le hs.2⟩
    have hhs : h s = scaleMetric (I := 𝓘(ℝ, BryantSpace)) c⁻¹ (inv_pos.mpr hc)
        (Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) (h' (c * s)) Φ) := by
      rw [hh s, scaleMetric_inv_scaleMetric hc]
    have hcoeff : 0 ≤ c⁻¹ * c ^ b := mul_nonneg (inv_pos.mpr hc).le (pow_nonneg hc.le b)
    rw [tensor02CovDerivNormWith_smul, abs_of_nonneg hcoeff]
    conv_lhs =>
      arg 2
      rw [hhs]
    rw [tensor02CovDerivNormWith_scaleMetric,
      ← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
      tensor02CovDerivNormWith_pullbackTensor02FieldCross]
    have hsqrt_inv : (Real.sqrt c⁻¹)⁻¹ = Real.sqrt c := by
      rw [Real.sqrt_inv, inv_inv]
    rw [hsqrt_inv]
    have hfactor : (c⁻¹ * c ^ b) * (Real.sqrt c) ^ (a + 2) =
        (Real.sqrt c) ^ (a + 2 * b) := by
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hc_b : c ^ b = (Real.sqrt c) ^ (2 * b) := by
        rw [pow_mul, hsq]
      rw [hc_b, pow_add, pow_add]
      calc (c⁻¹ * (Real.sqrt c) ^ (2 * b)) * ((Real.sqrt c) ^ a * (Real.sqrt c) ^ 2)
          = (c⁻¹ * c) * ((Real.sqrt c) ^ a * (Real.sqrt c) ^ (2 * b)) := by
            rw [hsq]; ring
        _ = (Real.sqrt c) ^ a * (Real.sqrt c) ^ (2 * b) := by
            rw [inv_mul_cancel₀ hc.ne', one_mul]
    rw [← mul_assoc, hfactor]
    have hweight : (Real.sqrt c) ^ (a + 2 * b) ≤ (max 1 (Real.sqrt c)) ^ k :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg c) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hab)
    have hclose := C.close a b hab (c * s) hcs (Φ y) (hK_map hy)
    have hη'_nn : 0 ≤ η' :=
      (Real.sqrt_nonneg _).trans (C.close 0 0 (Nat.zero_le k) (c * s) hcs (Φ y) (hK_map hy))
    calc (Real.sqrt c) ^ (a + 2 * b) *
          tensor02CovDerivNormWith a (C.jet b (c * s)) (h' (c * s)) (h' (c * s)) (Φ y)
        ≤ (Real.sqrt c) ^ (a + 2 * b) * η' :=
          mul_le_mul_of_nonneg_left hclose (by positivity)
      _ ≤ (max 1 (Real.sqrt c)) ^ k * η' :=
          mul_le_mul_of_nonneg_right hweight hη'_nn
      _ ≤ (max 1 (Real.sqrt c)) ^ k * (η / (max 1 (Real.sqrt c)) ^ k) :=
          mul_le_mul_of_nonneg_left hη' (by positivity)
      _ = η := by
          have hpos : (0 : ℝ) < (max 1 (Real.sqrt c)) ^ k := lt_of_lt_of_le zero_lt_one h1_le
          field_simp [hpos.ne']

end MetricComparisonTransportPublic

section FixedBryantBlowUp

/-- Pointed smooth Cheeger–Gromov blow-up at a finite first singular time to a **fixed**
three-dimensional Bryant steady gradient Ricci soliton `(h, f)` (`paper/generic-type-i.tex`,
Section 1, lines 97–108).  This is the exact same predicate as `HasBryantBlowUp g0`, with
`(h, f, hB)` fixed instead of existentially quantified. -/
def HasBryantBlowUpTo
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hB : IsBryantSoliton h f)
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  maximalTime g0 < ⊤ ∧
    ∃ (p : BryantSpace)
      (t : ℕ → ℝ) (x : ℕ → M) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
      (φ : ℕ → PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞),
      (∀ i, 0 ≤ t i ∧ ENNReal.ofReal (t i) < maximalTime g0) ∧
      Tendsto t atTop (𝓝 (maximalTime g0).toReal) ∧
      Tendsto Q atTop atTop ∧
      ExhaustsByOpen (fun i => (φ i).source) ∧
      (∀ i, p ∈ (φ i).source ∧ φ i p = x i) ∧
      ∀ (K : Set BryantSpace), IsCompact K → ∀ A : ℝ, 0 < A →
        ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          Icc (t i - A / Q i) (t i) ⊆ Ico 0 (maximalTime g0).toReal ∧
          K ⊆ (φ i).source ∧
          Nonempty (MetricComparisonOn
            (fun s => steadyFlow h f hB.1 s)
            (fun s => scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
            (φ i) K (Icc (-A) 0) k η)

/-- Pointed smooth blow-up to the fixed constructed Bryant steady soliton flow
`steadyFlow bryantMetric bryantPotential isBryantSoliton_bryant.1`. -/
abbrev HasFixedBryantBlowUp
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Prop :=
  HasBryantBlowUpTo bryantMetric bryantPotential isBryantSoliton_bryant g0

private theorem exhaustsByOpen_preimage_diffeomorph
    {U : ℕ → Set BryantSpace} (hU : ExhaustsByOpen U)
    (Φ : BryantSpace ≃ₘ⟮𝓘(ℝ, BryantSpace), 𝓘(ℝ, BryantSpace)⟯ BryantSpace) :
    ExhaustsByOpen (fun i => (Φ : BryantSpace → BryantSpace) ⁻¹' U i) where
  isOpen i := (hU.isOpen i).preimage Φ.continuous
  mono_step i := preimage_mono (hU.mono_step i)
  subset K hK := by
    obtain ⟨k0, hk0⟩ := hU.subset (Φ '' K) (hK.image Φ.continuous)
    exact ⟨k0, fun k hk y hy => hk0 k hk (mem_image_of_mem _ hy)⟩

/-- `HasBryantBlowUp g0` is unconditionally equivalent to `HasBryantBlowUpTo h₀ f₀ hB₀ g0`
for ANY fixed Bryant soliton `(h₀, f₀)`. -/
theorem hasBryantBlowUp_iff_hasBryantBlowUpTo
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (h₀ : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
    (f₀ : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hB₀ : IsBryantSoliton h₀ f₀)
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    HasBryantBlowUp g0 ↔ HasBryantBlowUpTo h₀ f₀ hB₀ g0 := by
  let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  constructor
  · rintro ⟨hfin, h', f', hB', p', t, x, Q, hQ, φ', ht, htLim, hQLim, hExh', hp', hConv'⟩
    obtain ⟨c, hc, Φ, hΦ_inner⟩ := bryantSoliton_unique h₀ f₀ h' f' hB₀ hB'
    have hΦ : Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace)) h' Φ =
        scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc h₀ := by
      apply SmoothRiemannianMetric.ext_inner
      intro y v w
      rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, hΦ_inner y v w]
    have hflow : ∀ s : ℝ,
        Diffeomorph.pullbackMetric (I := 𝓘(ℝ, BryantSpace))
          (steadyFlow (I := 𝓘(ℝ, BryantSpace)) h' f' hB'.1 (c * s)) Φ =
          scaleMetric (I := 𝓘(ℝ, BryantSpace)) c hc
            (steadyFlow (I := 𝓘(ℝ, BryantSpace)) h₀ f₀ hB₀.1 s) :=
      steadyFlow_homothety hB₀ hB' hc Φ hΦ
    let Q_new : ℕ → ℝ := fun i => c⁻¹ * Q i
    have hQ_new : ∀ i, 0 < Q_new i := fun i => mul_pos (inv_pos.mpr hc) (hQ i)
    let φ_new : ℕ → PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞ :=
      fun i => Φ.toPartialDiffeomorph.trans (φ' i)
    have hsrc : ∀ i, (φ_new i).source = (Φ : BryantSpace → BryantSpace) ⁻¹' (φ' i).source := by
      intro i
      ext z
      simp [φ_new, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
    refine ⟨hfin, Φ.symm p', t, x, Q_new, hQ_new, φ_new, ht, htLim, ?_, ?_, ?_, ?_⟩
    · exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hQLim
    · simpa only [hsrc] using exhaustsByOpen_preimage_diffeomorph hExh' Φ
    · intro i
      refine ⟨?_, ?_⟩
      · rw [hsrc i, mem_preimage, Φ.apply_symm_apply]
        exact (hp' i).1
      · dsimp only [φ_new, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
        change φ' i (Φ (Φ.symm p')) = x i
        rw [Φ.apply_symm_apply]
        exact (hp' i).2
    · intro K hK A hA k η hη
      let K' : Set BryantSpace := Φ '' K
      have hK' : IsCompact K' := hK.image Φ.continuous
      let A' : ℝ := c * A
      have hA' : 0 < A' := mul_pos hc hA
      have hmax_pos : (0 : ℝ) < (max 1 (Real.sqrt c)) ^ k :=
        lt_of_lt_of_le zero_lt_one (one_le_pow₀ (le_max_left _ _))
      let η' : ℝ := η / (max 1 (Real.sqrt c)) ^ k
      have hη' : 0 < η' := div_pos hη hmax_pos
      filter_upwards [hConv' K' hK' A' hA' k η' hη'] with i ⟨hIcc', hKφ', ⟨C'⟩⟩
      refine ⟨?_, ?_, ⟨?_⟩⟩
      · have hA_eq : A / Q_new i = A' / Q i := by
          dsimp only [Q_new, A']
          field_simp [hc.ne', (hQ i).ne']
        rwa [hA_eq]
      · rw [hsrc i]
        intro y hy
        exact hKφ' (mem_image_of_mem _ hy)
      · have hcomp := metricComparisonOn_pullback_homothety hc Φ hflow
          (fun _ hy => mem_image_of_mem _ hy) hKφ' rfl hη (le_refl η') C'
        have hmetric_eq :
            (fun s => scaleMetric (I := 𝓘(ℝ, BryantSpace)) c⁻¹ (inv_pos.mpr hc)
              (scaleMetric (I := 𝓘(ℝ, BryantSpace)) (Q i) (hQ i)
                (maximalFlowMetric g0 (t i + (c * s) / Q i)))) =
            (fun s => scaleMetric (I := 𝓘(ℝ, BryantSpace)) (Q_new i) (hQ_new i)
              (maximalFlowMetric g0 (t i + s / Q_new i))) := by
          funext s
          have htime : t i + (c * s) / Q i = t i + s / Q_new i := by
            dsimp only [Q_new]
            field_simp [hc.ne', (hQ i).ne']
          rw [htime]
          apply SmoothRiemannianMetric.ext_inner
          intro z v w
          simp only [scaleMetric_inner, Q_new]
          ring
        rw [hmetric_eq] at hcomp
        exact hcomp
  · rintro ⟨hfin, p, t, x, Q, hQ, φ, ht, htLim, hQLim, hExh, hp, hConv⟩
    exact ⟨hfin, h₀, f₀, hB₀, p, t, x, Q, hQ, φ, ht, htLim, hQLim, hExh, hp, hConv⟩

/-- `HasBryantBlowUp g0` is unconditionally equivalent to blowing up to the fixed constructed
Bryant soliton `(bryantMetric, bryantPotential)`. -/
theorem hasBryantBlowUp_iff_hasFixedBryantBlowUp
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    HasBryantBlowUp g0 ↔ HasFixedBryantBlowUp g0 :=
  hasBryantBlowUp_iff_hasBryantBlowUpTo bryantMetric bryantPotential isBryantSoliton_bryant g0

/-- `HasBryantBlowUp g0` is unconditionally equivalent to blowing up to any fixed positive
rescaling `scaleMetric c hc bryantMetric` of the constructed Bryant soliton. -/
theorem hasBryantBlowUp_iff_hasFixedRescaledBryantBlowUp
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (c : ℝ) (hc : 0 < c)
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    HasBryantBlowUp g0 ↔
      HasBryantBlowUpTo (scaleMetric c hc bryantMetric) bryantPotential
        ((isBryantSoliton_scaleMetric_iff c hc).mpr isBryantSoliton_bryant) g0 :=
  hasBryantBlowUp_iff_hasBryantBlowUpTo (scaleMetric c hc bryantMetric) bryantPotential
    ((isBryantSoliton_scaleMetric_iff c hc).mpr isBryantSoliton_bryant) g0

end FixedBryantBlowUp

end DifferentialGeometry.RicciFlow
