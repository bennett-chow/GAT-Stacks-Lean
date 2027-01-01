/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapOperations
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Geometry.Manifold.SmoothTensorPullbackTopology

/-!
# Smooth scalar weights on actual two-tensor fields

Multiplication by a smooth function reuses the pinned tensor producer. Its joint
continuity controls all component derivatives in the installed tensor topology.
-/

noncomputable section
open Bundle Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace SmoothTensorTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- Weight an actual smooth two-tensor by a bundled smooth scalar function. -/
def weight (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) :=
  tensor0SFieldSmulByFun ∞ u u.contMDiff A

/-- The weighting operation is literally the pinned geometric producer. -/
theorem weight_eq (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight u A = tensor0SFieldSmulByFun ∞ u u.contMDiff A := rfl

/-- A smooth weight multiplies the actual tensor in each fiber. -/
@[simp]
theorem weight_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) (x : M) :
    weight u A x = u x • A x := rfl

/-- In every genuine local frame, weighting is ordinary scalar multiplication of components. -/
theorem component_weight (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)))
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) (x : M) :
    component c i (weight u A) x = u x * component c i A x :=
  (c.isFrame.coeff i x).map_smul (u x) (A x)

/-- A varying smooth scalar function and a varying tensor give a jointly continuous weight. -/
theorem continuous_weight :
    Continuous (fun q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ ×
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) => weight q.1 q.2) := by
  apply (continuous_iff_joint_componentJet _).mpr
  intro c i n
  have h := continuous_iteratedFDerivWithin_mul c.chart.val.open_target
    (fun q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) =>
      SmoothMapTopology.contDiffOn_chart c.chart q.1)
    (fun q => contDiffOn_component c i q.2)
    (fun j => (SmoothMapTopology.continuous_iff_joint_chartJet Prod.fst).mp
      continuous_fst c.chart j)
    (fun j => (continuous_iff_joint_componentJet Prod.snd).mp continuous_snd c i j) n
  simpa only [componentJet_apply, component_weight, Function.comp_def] using h

/-- Joint weighting preserves arbitrary topological parameter dependence. -/
theorem continuous_weight_of_continuous {P : Type*} [TopologicalSpace P]
    {u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)}
    (hu : Continuous u) (hA : Continuous A) : Continuous (fun p => weight (u p) (A p)) :=
  continuous_weight.comp (hu.prodMk hA)

/-- Joint weighting preserves convergence along arbitrary filters. -/
theorem tendsto_weight {P : Type*} {l : Filter P}
    {u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)}
    {B : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)}
    (hu : Filter.Tendsto u l (𝓝 v)) (hA : Filter.Tendsto A l (𝓝 B)) :
    Filter.Tendsto (fun p => weight (u p) (A p)) l (𝓝 (weight v B)) :=
  continuous_weight.continuousAt.tendsto.comp (hu.prodMk_nhds hA)

/-- The zero scalar function gives the zero tensor. -/
@[simp]
theorem weight_zero (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight 0 A = 0 := by
  apply DFunLike.ext
  intro x
  change (0 : ℝ) • A x = 0
  exact zero_smul ℝ (A x)

/-- The unit scalar function acts as the identity on actual tensors. -/
@[simp]
theorem weight_one (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight 1 A = A := by
  apply DFunLike.ext
  intro x
  exact one_smul ℝ (A x)

/-- Weighting the zero tensor gives the zero tensor. -/
@[simp]
theorem weight_zero_tensor (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    weight u (0 : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) = 0 := by
  apply DFunLike.ext
  intro x
  exact smul_zero (u x)

/-- A sum of scalar functions distributes over weighting. -/
theorem weight_add (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight (u + v) A = weight u A + weight v A := by
  apply DFunLike.ext
  intro x
  exact add_smul (u x) (v x) (A x)

/-- A fixed scalar function acts additively on tensor fields. -/
theorem weight_add_tensor (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A B : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight u (A + B) = weight u A + weight u B := by
  apply DFunLike.ext
  intro x
  exact smul_add (u x) (A x) (B x)

/-- Multiplication of smooth scalar functions is composition of their tensor actions. -/
theorem weight_mul (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight (u * v) A = weight u (weight v A) := by
  apply DFunLike.ext
  intro x
  exact mul_smul (u x) (v x) (A x)

/-- Weighting commutes with real scalar multiplication of tensors. -/
theorem weight_smul (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight u (a • A) = a • weight u A := by
  apply DFunLike.ext
  intro x
  exact smul_comm (u x) a (A x)

/-- Real scalar multiplication of a smooth weight agrees with real tensor scaling. -/
theorem weight_smul_function (a : ℝ) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight (a • u) A = a • weight u A := by
  apply DFunLike.ext
  intro x
  exact mul_smul a (u x) (A x)

/-- A constant smooth function recovers the existing real scalar action. -/
theorem weight_const (a : ℝ) (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weight (ContMDiffMap.const a) A = a • A := rfl

/-- Weighting by a fixed smooth function is a continuous linear tensor operator. -/
def weightCLM (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) →L[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) where
  toFun := weight u
  map_add' := weight_add_tensor u
  map_smul' := weight_smul u
  cont := continuous_weight.comp (continuous_const.prodMk continuous_id)

/-- The continuous linear operator is actual pointwise tensor weighting. -/
@[simp]
theorem weightCLM_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    weightCLM u A = weight u A := rfl

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space M]

/-- Actual fixed pullback commutes with weighting by the actual pulled scalar function. -/
theorem pullback_weight (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    pullbackLM Φ (weight u A) =
      weight (SmoothMapTopology.pullbackCLM Φ.toContMDiffMap u) (pullbackLM Φ A) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  rw [pullbackLM_apply_slots, weight_apply, weight_apply]
  simp only [Tensor0SSpace.smul_apply, pullbackLM_apply_slots,
    SmoothMapTopology.pullbackCLM_apply]
  rfl

end SmoothTensorTopology
