/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracSquare
public import Smoothability.Topology.TangentSpinorCurvatureRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-! # The actual global zeroth-order spin curvature endomorphism -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
local instance curvatureEndoNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
local instance curvatureEndoSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
local instance curvatureEndoFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
local instance curvatureEndoBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance curvatureEndoVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance curvatureEndoSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The actual curvature contraction in a genuine original principal chart,
retaining the original negative Clifford and real curvature operators. -/
@[expose] def spinCurvatureEndomorphismInChart (a x : M) :
    s.spinorCore.Fiber x →L[ℝ] s.spinorCore.Fiber x :=
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
    s.spinConnection_contMDiff
  let c := s.smoothFrameLiftCover
  let C := fun i : Fin 4 => LinearMap.toContinuousLinearMap
    ((s.tangentCliffordFiber x (c.frameColumn a i x)).restrictScalars ℝ)
  (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
    (C i).comp ((C j).comp
      (s.spinConnection.curvatureTensorCLM x (c.frameColumn a i x) (c.frameColumn a j x)))

/-- Application changes no original map, fibre or operator order. -/
theorem spinCurvatureEndomorphismInChart_apply (a x : M) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
      s.spinConnection_contMDiff
    s.spinCurvatureEndomorphismInChart a x z =
      (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
        s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a i x)
          (s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a j x)
            (s.spinConnection.curvatureTensor x (s.smoothFrameLiftCover.frameColumn a i x)
              (s.smoothFrameLiftCover.frameColumn a j x) z)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
    s.spinConnection_contMDiff
  simp only [spinCurvatureEndomorphismInChart, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.restrictScalars_apply, CovariantDerivative.curvatureTensorCLM_apply]

/-- A globally defined actual fibre endomorphism, using a chart containing
its own centre. Its independence of this choice is proved below. -/
@[expose] def spinCurvatureEndomorphism (x : M) :
    s.spinorCore.Fiber x →L[ℝ] s.spinorCore.Fiber x :=
  s.spinCurvatureEndomorphismInChart x x

/-- The global curvature term is the actual zeroth-order remainder of the
original Dirac square and the already defined rough Laplacian. -/
theorem spinorDirac_sq (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    s.spinorDirac (s.spinorDirac ψ) x = s.spinorRoughLaplacian ψ hψ x +
      s.spinCurvatureEndomorphism x (ψ x) := by
  have h := s.spinorDirac_sq_inChart ψ hψ x x (s.smoothFrameLiftCover.mem_cover x)
  dsimp only at h
  rw [← s.spinCurvatureEndomorphismInChart_apply x x (ψ x)] at h
  exact h

/-- Every genuine original chart computes the same global endomorphism.
Matching-value smooth extensions are used only for this pointwise equality. -/
theorem spinCurvatureEndomorphism_eq_inChart (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) :
    s.spinCurvatureEndomorphism x = s.spinCurvatureEndomorphismInChart a x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  ext z
  obtain ⟨ψ, hψ, hval⟩ := FiberBundle.exists_contMDiff_section_eq I S
    (V := s.spinorCore.Fiber) (x := x) z
  have hglobal := s.spinorDirac_sq ψ hψ x
  have hlocal := s.spinorDirac_sq_inChart ψ hψ a x hx
  dsimp only at hlocal
  rw [← s.spinCurvatureEndomorphismInChart_apply a x (ψ x)] at hlocal
  rw [hval] at hglobal hlocal
  exact add_left_cancel (hglobal.symm.trans hlocal)

/-- Native smoothness is tested on all genuine smooth sections via the pinned
Hom-bundle criterion. No varying choices of extensions are differentiated. -/
theorem contMDiff_spinCurvatureEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] S) y (s.spinCurvatureEndomorphism y)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  apply (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := S) (G := S)
    (V := s.spinorCore.Fiber) (W := s.spinorCore.Fiber) s.spinCurvatureEndomorphism).mpr
  intro ψ hψ
  have h := (s.contMDiff_spinorDirac (s.spinorDirac ψ) (s.contMDiff_spinorDirac ψ hψ)).sub_section
    (s.contMDiff_spinorRoughLaplacian ψ hψ)
  apply h.congr
  intro y
  congr 1
  change s.spinCurvatureEndomorphism y (ψ y) =
    s.spinorDirac (s.spinorDirac ψ) y - s.spinorRoughLaplacian ψ hψ y
  rw [s.spinorDirac_sq ψ hψ y]
  abel

end Smoothability.TangentSpinLift
