/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.WeakLiouville
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.FrozenPositiveDefinite
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Reduction of a constant positive-definite principal part to the Euclidean Laplacian -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Parabolic.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def frameEquiv (b : Module.Basis (Fin d) ℝ V) : E ≃L[ℝ] V :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv

omit [NeZero d] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem frameEquiv_basis (b : Module.Basis (Fin d) ℝ V) (i : Fin d) :
    frameEquiv b (EuclideanSpace.basisFun (Fin d) ℝ i) = b i := by
  change b.equivFun.symm ((EuclideanSpace.basisFun (Fin d) ℝ i).ofLp) = _
  rw [EuclideanSpace.basisFun_apply, Module.Basis.equivFun_symm_apply]
  simp [EuclideanSpace.single]

def ellipticFrameEquiv (b : Module.Basis (Fin d) ℝ V) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) : E ≃L[ℝ] V :=
  (spdSqrtEquiv A hA).trans (frameEquiv b)

omit [NeZero d] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The product of two covectors contracts in the transformed orthonormal
basis exactly as contraction by the original matrix in the given basis. -/
theorem ellipticFrame_pairing (b : Module.Basis (Fin d) ℝ V) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) (p q : V →L[ℝ] ℝ) :
    ∑ i, p (ellipticFrameEquiv b A hA (EuclideanSpace.single i 1)) *
      q (ellipticFrameEquiv b A hA (EuclideanSpace.single i 1)) =
      ∑ i, ∑ j, A i j * (p (b i) * q (b j)) := by
  let e := frameEquiv b
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    (p.comp e.toContinuousLinearMap).smulRight (q.comp e.toContinuousLinearMap)
  have hh := spd_factorLap A hA B
  simp only [factorLap, matrixLap, B, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul, e,
    frameEquiv_basis] at hh
  simpa only [ellipticFrameEquiv, ContinuousLinearEquiv.trans_apply,
    ← EuclideanSpace.basisFun_apply] using hh

omit [NeZero d] in
/-- A linear equivalence between Euclidean spaces preserves the vanishing
of an integral, regardless of its Jacobian. -/
theorem integral_comp_equiv_zero (e : E ≃L[ℝ] V) (f : V → ℝ) (hf : (∫ x, f x) = 0) :
    (∫ x, f (e x)) = 0 := by
  let ν := (volume : Measure E).map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let em := e.toHomeomorph.toMeasurableEquiv
  have hh : (∫ x, f (e x)) = ∫ x, f x ∂ν := (integral_map_equiv em f).symm
  rw [hh, Measure.isAddLeftInvariant_eq_smul ν volume, integral_smul_nnreal_measure, hf, smul_zero]

omit [NeZero d] in
theorem weaklyHarmonicOnModel_comp_ellipticFrame (b : Module.Basis (Fin d) ℝ V)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {u : V → ℝ} (hu : ContDiff ℝ 1 u)
    (hweak : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ∑ i, ∑ j, A i j * (fderiv ℝ u x (b i) * fderiv ℝ φ x (b j))) = 0) :
    IsWeaklyHarmonicOnModel (u ∘ ellipticFrameEquiv b A hA) := by
  let e := ellipticFrameEquiv b A hA
  intro ψ hψ hψc
  let φ := ψ ∘ e.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp e.symm.contDiff
  have hφc : HasCompactSupport φ := hψc.comp_homeomorph e.symm.toHomeomorph
  have hzero := integral_comp_equiv_zero e _ (hweak φ hφ hφc)
  apply Eq.trans _ hzero
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have huw := fderiv_comp x (hu.differentiable (by norm_num) (e x)) e.differentiableAt
  have hψw : φ ∘ e = ψ := by ext z; simp [φ, Function.comp_def]
  have hφw := fderiv_comp x (hφ.differentiable (by simp) (e x)) e.differentiableAt
  rw [hψw] at hφw
  change inner ℝ (DeGiorgi.smoothGradField (u ∘ e) x) (DeGiorgi.smoothGradField ψ x) = _
  rw [PiLp.inner_apply]
  change (∑ i, (fderiv ℝ ψ x (EuclideanSpace.single i 1)) *
    (fderiv ℝ (u ∘ e) x (EuclideanSpace.single i 1))) = _
  rw [huw, hφw, e.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  apply Eq.trans _ (ellipticFrame_pairing b A hA (fderiv ℝ u (e x)) (fderiv ℝ φ (e x)))
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem fderiv_eq_of_weak_constant_frame (b : Module.Basis (Fin d) ℝ V)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {u : V → ℝ} (hu : ContDiff ℝ 1 u)
    (hweak : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ∑ i, ∑ j, A i j * (fderiv ℝ u x (b i) * fderiv ℝ φ x (b j))) = 0)
    {C α : ℝ≥0} (hα : α < 1) (hH : HolderWith C α (fderiv ℝ u)) (x y : V) :
    fderiv ℝ u x = fderiv ℝ u y := by
  let e := ellipticFrameEquiv b A hA
  let L := (ContinuousLinearMap.compL ℝ E V ℝ).flip e.toContinuousLinearMap
  have hD (z : E) : fderiv ℝ (u ∘ e) z = L (fderiv ℝ u (e z)) := by
    rw [fderiv_comp z (hu.differentiable (by norm_num) _) e.differentiableAt, e.fderiv]
    rfl
  have hH' := L.lipschitzWith.holderWith.comp
    (hH.comp e.toContinuousLinearMap.lipschitzWith.holderWith)
  have hH'' : HolderWith (‖L‖₊ * (C * ‖e.toContinuousLinearMap‖₊ ^ (α : ℝ))) α
      (fderiv ℝ (u ∘ e)) := by
    rw [show fderiv ℝ (u ∘ e) = (fun z => L (fderiv ℝ u (e z))) from funext hD]
    simpa only [Function.comp_def, mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one,
      ContinuousLinearEquiv.coe_coe] using hH'
  have hw := (weaklyHarmonicOnModel_comp_ellipticFrame b hA hu hweak).fderiv_eq
    (hu.comp e.contDiff) hα hH'' (e.symm x) (e.symm y)
  rw [hD, hD, e.apply_symm_apply, e.apply_symm_apply] at hw
  ext v
  have heval := DFunLike.congr_fun hw (e.symm v)
  change fderiv ℝ u x (e (e.symm v)) = fderiv ℝ u y (e (e.symm v)) at heval
  simpa only [e.apply_symm_apply] using heval

end DifferentialGeometry.HarmonicRadius
