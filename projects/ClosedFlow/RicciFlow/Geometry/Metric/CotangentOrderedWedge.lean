/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CotangentTransport
import RicciFlow.Analysis.InnerProductSpace.SimpleMusicalCovectorWedge

/-! # Ordered cotangent wedges in the actual metric

Bamler, arXiv:2009.03243v2, RF-30-arxiv-2.tex, §17.2, `eq_omega_l_def`
and the Gram identity in `Lem_transformation_estimates`, fix the intended normalization.
Chow–Chow, GSM245, tex/chow-lecture08.tex, differential-forms subsection,
uses tangent rows and covector columns. These references are not proof dependencies.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The prescribed ordered covector wedges agree across metric replacement, equal
the actual sharp musical image, and satisfy determinant evaluation and Hilbert transport. -/
theorem cotangent_ordered_wedge_metric_transport :
  ∀ (g : SmoothRiemannianMetric I M) (x : M),
    let DC := cotangentMetricData (I := I) g x
    let DT := (tangentMetricData (I := I) g x).metric
    let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
      cotangentToCLM (I := I)
    let S0 := cotangentSharpLinear (I := I) g x
    let omega0 : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
          (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I x) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
    letI : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
      DC.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
      DC.toInnerProductSpaceOfTopology
    letI : NormedAddCommGroup (TangentSpace I x) :=
      DT.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      DT.toInnerProductSpaceOfTopology
    let q : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
      fun α => LinearMap.toContinuousLinearMap ((q0 α).toLinearMap)
    let sharpCLM : Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x :=
      LinearMap.toContinuousLinearMap S0
    let omega : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
          (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I x) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q (α 0)) (rec (fun i : Fin n => α i.succ)))
    ∀ (l : ℕ) (α : Fin l → Tensor0SSpace 1 I x),
      omega l α = omega0 l α ∧
      omega l α = exteriorPower.musicalEquiv l
        (exteriorPower.mapContinuousLinearMap l sharpCLM
          (exteriorPower.ιMulti ℝ l α)) ∧
      (∀ v : Fin l → TangentSpace I x,
        omega l α v = (Matrix.of
          (fun i j : Fin l => q0 (α j) (v i))).det) ∧
      ‖(exteriorPower.musicalEquiv l).symm (omega l α)‖ =
        ‖exteriorPower.ιMulti ℝ l α‖ := by
  intro g x
  let DC := cotangentMetricData (I := I) g x
  let DT := (tangentMetricData (I := I) g x).metric
  let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    cotangentToCLM (I := I)
  let S0 := cotangentSharpLinear (I := I) g x
  let omega0 : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
  have htransport := cotangent_metric_transport (I := I) g x
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
    DC.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
    DC.toInnerProductSpaceOfTopology
  let : NormedAddCommGroup (TangentSpace I x) :=
    DT.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    DT.toInnerProductSpaceOfTopology
  let q : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    fun α => LinearMap.toContinuousLinearMap ((q0 α).toLinearMap)
  let sharpCLM : Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x :=
    LinearMap.toContinuousLinearMap S0
  let omega : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (q (α 0)) (rec (fun i : Fin n => α i.succ)))
  have hq (a : Tensor0SSpace 1 I x) : q a = innerSL ℝ (S0 a) :=
    (htransport.2.1 a).2.2.1
  have hq0 (a : Tensor0SSpace 1 I x) : q a = q0 a := by
    ext v
    rfl
  have hold (l : ℕ) (α : Fin l → Tensor0SSpace 1 I x) : omega l α = omega0 l α := by
    induction l with
    | zero => rfl
    | succ n ih =>
      change ContinuousAlternatingMap.covectorWedge (q (α 0))
        (omega n (fun i => α i.succ)) =
        ContinuousAlternatingMap.covectorWedge (q0 (α 0))
          (omega0 n (fun i => α i.succ))
      rw [hq0, ih]
  have hmusical (l : ℕ) (α : Fin l → Tensor0SSpace 1 I x) :
      omega l α = exteriorPower.musicalEquiv l
        (exteriorPower.ιMulti ℝ l (fun i => S0 (α i))) := by
    induction l with
    | zero =>
      ext v
      rw [exteriorPower.musicalEquiv_ιMulti_apply]
      simp [omega]
    | succ n ih =>
      change ContinuousAlternatingMap.covectorWedge (q (α 0))
        (omega n (fun i => α i.succ)) = _
      rw [hq, ih, exteriorPower.covectorWedge_musicalEquiv_ιMulti]
      congr 2
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  change ∀ (l : ℕ) (α : Fin l → Tensor0SSpace 1 I x),
    omega l α = omega0 l α ∧
    omega l α = exteriorPower.musicalEquiv l
      (exteriorPower.mapContinuousLinearMap l sharpCLM (exteriorPower.ιMulti ℝ l α)) ∧
    (∀ v : Fin l → TangentSpace I x,
      omega l α v = (Matrix.of (fun i j : Fin l => q0 (α j) (v i))).det) ∧
    ‖(exteriorPower.musicalEquiv l).symm (omega l α)‖ = ‖exteriorPower.ιMulti ℝ l α‖
  intro l α
  have hmap : omega l α = exteriorPower.musicalEquiv l
      (exteriorPower.mapContinuousLinearMap l sharpCLM
        (exteriorPower.ιMulti ℝ l α)) := by
    rw [exteriorPower.mapContinuousLinearMap_ιMulti]
    exact hmusical l α
  refine ⟨hold l α, hmap, ?_, ?_⟩
  · intro v
    rw [hmusical, exteriorPower.musicalEquiv_ιMulti_apply]
    congr 1
    ext i j
    exact (congrArg (fun f : TangentSpace I x →L[ℝ] ℝ => f (v i)) (hq (α j))).symm
  · rw [hmap, ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨s, _, hisometry⟩ := htransport.2.2
    exact (hisometry l (exteriorPower.ιMulti ℝ l α)).2

end DifferentialGeometry
