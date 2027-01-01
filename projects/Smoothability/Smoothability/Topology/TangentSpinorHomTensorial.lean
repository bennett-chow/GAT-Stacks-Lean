/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionRegularity
public import Smoothability.Topology.TangentMetricConnection
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-! # Tensoriality of the corrected original spinor Hom derivative -/

public section
noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift

local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance homTensorialAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance homTensorialSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance homTensorialBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance homTensorialVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance homTensorialSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- For a differentiable ORIGINAL Hom-bundle section, subtracting its action
on the original Levi-Civita derivative cancels the scalar derivative term.
The result is tensorial in the tangent section, with the original spinor
connection, metric, total-space topology and selected smooth atlas. -/
theorem spinConnection_hom_apply_tensorial
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y) (x : M)
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] S))
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y)) x) :
    TensorialAt I F
      (fun Y => s.spinConnection (fun y => A y (Y y)) x -
        (A x).comp (s.tangentMetricConnection Y x)) x := by
  constructor
  · intro f Y hf hY
    have hAY := hA.clm_bundle_apply hY
    have hmap : (fun y => A y ((f • Y) y)) = f • (fun y => A y (Y y)) := by
      funext y
      exact (A y).map_smul (f y) (Y y)
    rw [hmap, s.spinConnection.isCovariantDerivativeOnUniv.leibniz hAY hf,
      s.tangentMetricConnection.isCovariantDerivativeOnUniv.leibniz hY hf]
    ext v
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_sub]
    abel
  · intro Y Z hY hZ
    have hAY := hA.clm_bundle_apply hY
    have hAZ := hA.clm_bundle_apply hZ
    have hmap : (fun y => A y ((Y + Z) y)) =
        (fun y => A y (Y y)) + (fun y => A y (Z y)) := by
      funext y
      exact (A y).map_add (Y y) (Z y)
    rw [hmap, s.spinConnection.isCovariantDerivativeOnUniv.add hAY hAZ,
      s.tangentMetricConnection.isCovariantDerivativeOnUniv.add hY hZ]
    ext v
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_add]
    abel

end Smoothability.TangentSpinLift
