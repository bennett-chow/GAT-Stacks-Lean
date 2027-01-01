/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartOperator
public import Smoothability.Topology.TangentDiracChartBound

/-! # Fixed-direction coefficients of the actual original chart Dirac operator -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold Module Set
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance fixedDiracCoefficientAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance fixedDiracCoefficientRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance fixedDiracCoefficientComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
local instance fixedDiracCoefficientBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance fixedDiracCoefficientRealVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance fixedDiracCoefficientComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance fixedDiracCoefficientSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance fixedDiracCoefficientMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The fixed ORIGINAL negative Clifford matrix, bundled complex-linearly on
its unchanged finite-Pi normed spinor carrier. -/
@[expose] def diracCliffordCoordinate (i : Fin 4) : S →L[ℂ] S :=
  (-Complex.I) • (Matrix.toLin' (symbol (Pi.single i 1))).toContinuousLinearMap

/-- Principal coefficients in a genuine fixed real basis of the ORIGINAL model.
Their scalar coordinates come from the ACTUAL tangent frame and base chart. -/
@[expose] def spinorDiracChartPrincipalCoefficient (a b : M)
    (β : Basis (Fin 4) ℝ F) (j : Fin 4) (y : F) : S →L[ℂ] S :=
  let x := (extChartAt I a).symm y
  ∑ i : Fin 4, β.repr ((trivializationAt F (TangentSpace I) a).continuousLinearMapAt ℝ x
    (s.smoothFrameLiftCover.frameColumn b i x)) j • diracCliffordCoordinate i

/-- The zeroth-order coefficient retains the ORIGINAL connection term and
its original multiplication order: Clifford action AFTER connection action. -/
@[expose] def spinorDiracChartZeroCoefficient (a b : M) (y : F) : S →L[ℂ] S :=
  let x := (extChartAt I a).symm y
  ∑ i : Fin 4, (diracCliffordCoordinate i).comp
    (s.spinConnectionCoefficient b x (s.smoothFrameLiftCover.frameColumn b i x))

/-- This fixed-direction expression is exactly the ORIGINAL variable-direction
operator, for every model function. The equality is algebraic and does not
assume smoothness of the function or coefficients outside their genuine domains. -/
theorem spinorDiracChartOperator_eq_fixedDirections (a b : M)
    (β : Basis (Fin 4) ℝ F) (φ : F → S) (y : F) :
    s.spinorDiracChartOperator a b φ y =
      (∑ j : Fin 4, s.spinorDiracChartPrincipalCoefficient a b β j y
        (fderiv ℝ φ y (β j))) + s.spinorDiracChartZeroCoefficient a b y (φ y) := by
  let x := (extChartAt I a).symm y
  let w := fun i => (trivializationAt F (TangentSpace I) a).continuousLinearMapAt ℝ x
    (s.smoothFrameLiftCover.frameColumn b i x)
  have he (i : Fin 4) : fderiv ℝ φ y (w i) =
      ∑ j : Fin 4, β.repr (w i) j • fderiv ℝ φ y (β j) := by
    have h := congrArg (fderiv ℝ φ y) (β.sum_repr (w i))
    simpa only [map_sum, map_smul] using h.symm
  change (∑ i : Fin 4, diracCliffordCoordinate i
    (fderiv ℝ φ y (w i) +
      s.spinConnectionCoefficient b x (s.smoothFrameLiftCover.frameColumn b i x) (φ y))) = _
  simp only [map_add, Finset.sum_add_distrib]
  congr 1
  · simp only [he, map_sum, ContinuousLinearMap.map_smul_of_tower,
      spinorDiracChartPrincipalCoefficient, sum_apply, smul_apply]
    exact Finset.sum_comm

/-- Every principal coefficient is genuinely smooth on the ORIGINAL chart
interior intersected with the actual selected principal cover. -/
theorem contDiffOn_spinorDiracChartPrincipalCoefficient (a b : M)
    (β : Basis (Fin 4) ℝ F) (j : Fin 4) (Ω : Set F)
    (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b) :
    ContDiffOn ℝ ∞ (s.spinorDiracChartPrincipalCoefficient a b β j) Ω := by
  let _ : FiniteDimensional ℝ F := β.finiteDimensional_of_finite
  let e := trivializationAt F (TangentSpace I) a
  let c := s.smoothFrameLiftCover
  let U := e.baseSet ∩ (c.cover b : Set M)
  have hU : IsOpen U := e.open_baseSet.inter (c.cover b).isOpen
  let w := fun (i : Fin 4) x => e.continuousLinearMapAt ℝ x (c.frameColumn b i x)
  have hw (i : Fin 4) : ContMDiffOn I 𝓘(ℝ, F) ∞ (w i) U := by
    have hv := (e.contMDiffOn_section_iff hU inter_subset_left).mp
      ((c.contMDiffOn_frameColumn b i).mono inter_subset_right)
    apply hv.congr
    intro x hx
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx.1 _
  have hwc (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => w i ((extChartAt I a).symm y)) Ω := by
    intro y hy
    have hyt := interior_subset (hΩ hy)
    have hbase : (extChartAt I a).symm y ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I a).map_target hyt
    have hxU : (extChartAt I a).symm y ∈ U := ⟨hbase, hb y hy⟩
    have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y hyt).contMDiffAt
      (mem_interior_iff_mem_nhds.mp (hΩ hy))
    exact (((hw i _ hxU).contMDiffAt (hU.mem_nhds hxU)).comp y hi).contDiffAt.contDiffWithinAt
  let L : F →L[ℝ] ℝ := (β.coord j).toContinuousLinearMap
  have hl (i : Fin 4) : ContDiffOn ℝ ∞
      (fun y => β.repr (w i ((extChartAt I a).symm y)) j) Ω :=
    L.contDiff.comp_contDiffOn (hwc i)
  exact ContDiffOn.sum fun i _ => (hl i).smul_const (diracCliffordCoordinate i)

/-- Smoothness of the actual connection produces smoothness of the original
zeroth-order coefficient; no arbitrary coefficient regularity is supplied. -/
theorem contDiffOn_spinorDiracChartZeroCoefficient (a b : M) (Ω : Set F)
    (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b) :
    ContDiffOn ℝ ∞ (s.spinorDiracChartZeroCoefficient a b) Ω := by
  let c := s.smoothFrameLiftCover
  let G := fun (i : Fin 4) x => s.spinConnectionCoefficient b x (c.frameColumn b i x)
  have hG (i : Fin 4) : ContMDiffOn I 𝓘(ℝ, S →L[ℂ] S) ∞ (G i) (c.cover b) :=
    s.contMDiffOn_spinConnectionCoefficient_apply b subset_rfl (c.frameColumn b i)
      (c.contMDiffOn_frameColumn b i)
  have hGc (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => G i ((extChartAt I a).symm y)) Ω := by
    intro y hy
    have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y
      (interior_subset (hΩ hy))).contMDiffAt (mem_interior_iff_mem_nhds.mp (hΩ hy))
    exact (((hG i _ (hb y hy)).contMDiffAt ((c.cover b).isOpen.mem_nhds (hb y hy))).comp y
      hi).contDiffAt.contDiffWithinAt
  have hterm (i : Fin 4) : ContDiffOn ℝ ∞
      (fun y => (diracCliffordCoordinate i).comp (G i ((extChartAt I a).symm y))) Ω := by
    let K : (S →L[ℂ] S) →L[ℝ] (S →L[ℂ] S) :=
      (ContinuousLinearMap.compL ℂ S S S (diracCliffordCoordinate i)).restrictScalars ℝ
    exact K.contDiff.comp_contDiffOn (hGc i)
  exact ContDiffOn.sum fun i _ => hterm i

end Smoothability.TangentSpinLift
