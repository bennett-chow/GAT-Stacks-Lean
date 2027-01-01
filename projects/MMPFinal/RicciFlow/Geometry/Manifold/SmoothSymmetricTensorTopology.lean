/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorTopology
import RicciFlow.Geometry.Metric.PositiveTensorTopology
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The closed symmetric tensor subspace and its open positive cone

Symmetry is a closed condition in the genuine compact-open smooth tensor topology.
On a compact manifold, pointwise positive definiteness is open: joint evaluation
pulls back the actual open positive locus of the tensor bundle, and projection
along the compact manifold sends its closed complement to a closed set.
-/

noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Tensor0SBundle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Symmetric fields form a closed submodule of the actual smooth two-tensor space. -/
theorem isClosed_symmetricSubmodule :
    IsClosed (symmetricSubmodule (I := 𝓘(ℝ, E)) (M := M) :
      Set (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))) := by
  have heval (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      Continuous fun A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) => A x ![v, w] :=
    (show @Continuous (ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 => TangentSpace 𝓘(ℝ, E) x) ℝ) ℝ
        ContinuousMultilinearMap.instTopologicalSpace inferInstance
        (fun T => T ![v, w]) from continuous_eval_const _).comp
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := 𝓘(ℝ, E)) 2 x).continuous.comp
        (SmoothTensorTopology.continuous_eval_at x))
  change IsClosed {A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) |
    ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), A x ![v, w] = A x ![w, v]}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun v => isClosed_iInter fun w =>
    isClosed_eq (heval x v w) (heval x w v)

/-- The positive cone is open in the symmetric smooth tensor subspace on a compact manifold. -/
theorem isOpen_positiveCone [CompactSpace M] :
    IsOpen (positiveCone (I := 𝓘(ℝ, E)) (M := M)) := by
  let bad : Set ((symmetricSubmodule (I := 𝓘(ℝ, E)) (M := M)) × M) :=
    {z | ¬ ∀ v : TangentSpace 𝓘(ℝ, E) z.2, v ≠ 0 → 0 < z.1.val z.2 ![v, v]}
  have hev : Continuous (fun z : (symmetricSubmodule (I := 𝓘(ℝ, E)) (M := M)) × M =>
      TotalSpace.mk' (Tensor0SModel 2 ℝ E) z.2 (z.1.val z.2)) :=
    SmoothTensorTopology.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hbad : IsClosed bad :=
    (isOpen_positiveTotalSpace (I := 𝓘(ℝ, E)) (M := M)).isClosed_compl.preimage hev
  have hproj := isClosedMap_fst_of_compactSpace bad hbad
  convert hproj.isOpen_compl using 1
  ext A
  simp only [positiveCone, bad, mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists,
    exists_and_right, exists_eq_right]
  simp

/-- Continuity of an arbitrary family of symmetric tensors is equivalent to joint continuity
of all of its actual spatial component derivatives. -/
theorem continuous_iff_joint_componentJet {P : Type*} [TopologicalSpace P]
    (A : P → symmetricSubmodule (I := 𝓘(ℝ, E)) (M := M)) :
    Continuous A ↔ ∀ (c : SmoothTensorTopology.ChartFrame E M) i j,
      Continuous fun z : P × c.chart.val.target =>
        SmoothTensorTopology.componentJet c i j (A z.1).val z.2 := by
  constructor
  · intro h
    exact (SmoothTensorTopology.continuous_iff_joint_componentJet _).mp
      (continuous_subtype_val.comp h)
  · intro h
    exact ((SmoothTensorTopology.continuous_iff_joint_componentJet _).mpr h).subtype_mk
      (fun p => (A p).property)
end DifferentialGeometry.Tensor0SBundle
