/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.SimpleMusicalUnary
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import DifferentialGeometry.Geometry.Metric.ExteriorPowerSmooth
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

/-! # Cotangent transport in the actual Riemannian metric

The original cotangent evaluation and sharp are captured before installing the metric
norms. The sharp is an isometry for the actual dual and tangent metrics, including on
all exterior elements. No equality with the original coordinate norms is used.

The intended Ricci-flow normalization is Bamler, arXiv:2009.03243v2, §17.2,
`eq_omega_l_def`, and the Gram determinant identity in the proof of
`Lem_transformation_estimates`, RF-30-arxiv-2.tex. The unary form convention is
Chow–Chow, GSM245, tex/chow-lecture08.tex, differential-forms subsection,
simple-wedge determinant formula. These are mathematical references, not proof dependencies.
-/

set_option autoImplicit false
noncomputable section

open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual cotangent sharp identifies the dual metric with the tangent metric,
with the same algebraic evaluation and with norm preservation on every exterior power. -/
theorem cotangent_metric_transport :
  ∀ (g : SmoothRiemannianMetric I M) (x : M),
    let DC := cotangentMetricData (I := I) g x
    let DT := (tangentMetricData (I := I) g x).metric
    let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
      cotangentToCLM (I := I)
    let A0 : Tensor0SSpace 1 I x →ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
      cotangentToDualLinear (I := I)
    let S0 : Tensor0SSpace 1 I x →ₗ[ℝ] TangentSpace I x :=
      cotangentSharpLinear (I := I) g x
    letI : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
      DC.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
      DC.toInnerProductSpaceOfTopology
    letI : NormedAddCommGroup (TangentSpace I x) :=
      DT.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      DT.toInnerProductSpaceOfTopology
    letI : CompleteSpace (TangentSpace I x) :=
      FiniteDimensional.complete ℝ (TangentSpace I x)
    let q : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
      fun α => LinearMap.toContinuousLinearMap ((q0 α).toLinearMap)
    let sharpCLM : Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x :=
      LinearMap.toContinuousLinearMap S0
    (sharpCLM.toLinearMap = S0) ∧
    (∀ α : Tensor0SSpace 1 I x,
      (q α).toLinearMap = A0 α ∧
      (∀ v : TangentSpace I x, q α v = q0 α v) ∧
      q α = innerSL ℝ (S0 α) ∧
      q α = InnerProductSpace.toDual ℝ (TangentSpace I x) (S0 α) ∧
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (q α) = S0 α ∧
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ
        (0 : Fin 1) (q α) =
        exteriorPower.musicalEquiv 1
          (exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 => S0 α)) ∧
      ‖q α‖ = ‖α‖) ∧
    ∃ s : (Tensor0SSpace 1 I x) →ₗᵢ[ℝ] TangentSpace I x,
      s.toLinearMap = S0 ∧
      ∀ (l : ℕ) (U : ⋀[ℝ]^l (Tensor0SSpace 1 I x)),
        exteriorPower.mapContinuousLinearMap l sharpCLM U =
          exteriorPower.map l S0 U ∧
        ‖exteriorPower.mapContinuousLinearMap l sharpCLM U‖ = ‖U‖ := by
  intro g x
  let DC := cotangentMetricData (I := I) g x
  let DT := (tangentMetricData (I := I) g x).metric
  let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    cotangentToCLM (I := I)
  let A0 : Tensor0SSpace 1 I x →ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    cotangentToDualLinear (I := I)
  let S0 : Tensor0SSpace 1 I x →ₗ[ℝ] TangentSpace I x :=
    cotangentSharpLinear (I := I) g x
  have hinner (α β : Tensor0SSpace 1 I x) :
      DT.inner (S0 α) (S0 β) = DC.inner α β := rfl
  have heval (α : Tensor0SSpace 1 I x) (v : TangentSpace I x) :
      DT.inner (S0 α) v = q0 α v :=
    cotangentSharp_inner (I := I) g x α v
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) := DC.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) := DC.toInnerProductSpaceOfTopology
  let : NormedAddCommGroup (TangentSpace I x) := DT.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) := DT.toInnerProductSpaceOfTopology
  let : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  let q : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    fun α => LinearMap.toContinuousLinearMap ((q0 α).toLinearMap)
  let sharpCLM : Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x :=
    LinearMap.toContinuousLinearMap S0
  let s : (Tensor0SSpace 1 I x) →ₗᵢ[ℝ] TangentSpace I x :=
    S0.isometryOfInner hinner
  have hq (α : Tensor0SSpace 1 I x) : q α = innerSL ℝ (S0 α) := by
    ext v
    exact (heval α v).symm
  have hdual (α : Tensor0SSpace 1 I x) :
      q α = InnerProductSpace.toDual ℝ (TangentSpace I x) (S0 α) := hq α
  refine ⟨rfl, ?_, s, rfl, ?_⟩
  · intro α
    refine ⟨rfl, fun _ => rfl, hq α, hdual α, ?_, ?_, ?_⟩
    · change (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (q α) = S0 α
      rw [hdual α]
      exact (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm_apply_apply (S0 α)
    · change ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ
        (0 : Fin 1) (q α) = exteriorPower.musicalEquiv 1
          (exteriorPower.ιMulti ℝ 1 (fun _ : Fin 1 => S0 α))
      rw [hq α]
      exact exteriorPower.ofSubsingleton_innerSL_eq_musicalEquiv_ιMulti (S0 α)
    · change ‖q α‖ = ‖α‖
      rw [hdual α, (InnerProductSpace.toDual ℝ (TangentSpace I x)).norm_map]
      exact s.norm_map α
  · intro l U
    refine ⟨rfl, ?_⟩
    exact (LinearMap.norm_map_iff_inner_map_map
      (exteriorPower.map l s.toLinearMap)).mpr
        (exteriorPower.inner_map_linearIsometry l s) U

end DifferentialGeometry
