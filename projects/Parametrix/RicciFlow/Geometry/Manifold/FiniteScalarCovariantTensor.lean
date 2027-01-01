/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteJetRepresentatives
import RicciFlow.Geometry.Manifold.FiniteCovariantJetLocality
import RicciFlow.Geometry.Manifold.FiniteScalarCovariantChart
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Intrinsic covariant tensors for finitely differentiable scalar functions

A smooth representative of the actual finite jet supplies a genuine intrinsic
tensor in the pinned tensor bundle. Its components equal the finite Levi-Civita
recurrence in every chart, which proves independence of the representative and
agreement with the existing smooth intrinsic derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)

/-- A selected global smooth representative of the actual finite scalar jet. -/
def scalarJetRepresentative {m : ℕ} (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f)
    (x : M) : C^∞⟮I, M; ℝ⟯ :=
  Classical.choose (FiniteManifoldJets.exists_smooth_representative hf x)

/-- The representative has the same actual finite jets in every chart. -/
theorem scalarJetRepresentative_spec {m : ℕ} (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x p : M) (hp : x ∈ (extChartAt I p).source)
    {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k ((scalarJetRepresentative f hf x : M → ℝ) ∘
      (extChartAt I p).symm) (extChartAt I p x) =
        iteratedFDeriv ℝ k (f ∘ (extChartAt I p).symm) (extChartAt I p x) :=
  Classical.choose_spec (FiniteManifoldJets.exists_smooth_representative hf x) p hp k hk

/-- The genuine intrinsic mth covariant tensor of a Cm scalar input.
It is characterized independently of the selected smooth jet representative. -/
def finiteScalarCovariantTensor (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x : M) : Tensor0SSpace (0 + m) I x :=
  iterCov g 0 (Tensor0SField.fromScalarField ∞ (scalarJetRepresentative f hf x)
    (scalarJetRepresentative f hf x).contMDiff) m x

private theorem representative_component_eq (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (u : C^∞⟮I, M; ℝ⟯) (p : M)
    {x : M} (hp : x ∈ (extChartAt I p).source)
    (hjet : ∀ k ≤ m, iteratedFDeriv ℝ k ((u : M → ℝ) ∘ (extChartAt I p).symm)
      (extChartAt I p x) = iteratedFDeriv ℝ k (f ∘ (extChartAt I p).symm)
        (extChartAt I p x)) (a : Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E) :
    SmoothScalarCovariantDerivatives.chartComponent g p m u (extChartAt I p x) a =
      finiteScalarChartComponent g p m f (extChartAt I p x) a := by
  have ht := (extChartAt I p).map_source hp
  rw [← finiteScalarChartComponent_eq_smooth g p u m _ ht a]
  have hΓ (i j k) : ContDiffOn ℝ ∞ (fun y => chartChristoffel g p i j k y)
      (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) g p i j k
  have h := coordinateIterate_jet_congr (m := m) (q := 0) (isOpen_extChartAt_target p)
    (chartModelBasis E) (fun y i j k => chartChristoffel g p i j k y) hΓ
    (by simpa only [Nat.add_zero] using
      ((u.contMDiff.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm p)).contDiffOn)
    (by simpa only [Nat.add_zero] using
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn)
    ht (by simpa only [Nat.add_zero] using hjet) a (k := 0) le_rfl
  exact congrArg (fun T => T (fun j : Fin 0 => Fin.elim0 j)) h

/-- The finite intrinsic tensor has exactly the actual finite recurrence
components in every genuine metric chart containing the evaluation point. -/
theorem finiteScalarCovariantTensor_chart (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (p : M) {x : M}
    (hp : x ∈ (extChartAt I p).source) (a : Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E) :
    finiteScalarCovariantTensor g m f hf x
      (fun j => chartBasisVecFiber (I := I) p (a j) x) =
        finiteScalarChartComponent g p m f (extChartAt I p x) a := by
  have h := representative_component_eq g m f hf (scalarJetRepresentative f hf x) p hp
    (fun k hk => scalarJetRepresentative_spec f hf x p hp hk) a
  unfold SmoothScalarCovariantDerivatives.chartComponent at h
  rw [(extChartAt I p).left_inv hp] at h
  exact h

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_eq_of_center_components {m : ℕ} (x : M)
    {T U : Tensor0SSpace m I x}
    (h : ∀ a : Fin m → CoordinateIdx (𝕜 := ℝ) E,
      T (fun j => chartBasisVecFiber (I := I) x (a j) x) =
        U (fun j => chartBasisVecFiber (I := I) x (a j) x)) : T = U := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin m =>
    chartBasisFamily (I := I) x (FiberBundle.mem_baseSet_trivializationAt' x))
  intro a
  change T (fun j => chartBasisFamily (I := I) x _ (a j)) =
    U (fun j => chartBasisFamily (I := I) x _ (a j))
  simpa only [chartBasisFamily_apply] using h a

/-- Any smooth representative with the same finite jet in the centered
chart gives the same intrinsic tensor. Choice cannot change the result. -/
theorem finiteScalarCovariantTensor_eq_of_jet (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (u : C^∞⟮I, M; ℝ⟯) (x : M)
    (hjet : ∀ k ≤ m, iteratedFDeriv ℝ k ((u : M → ℝ) ∘ (extChartAt I x).symm)
      (extChartAt I x x) = iteratedFDeriv ℝ k (f ∘ (extChartAt I x).symm)
        (extChartAt I x x)) :
    finiteScalarCovariantTensor g m f hf x =
      iterCov g 0 (Tensor0SField.fromScalarField ∞ u u.contMDiff) m x := by
  apply tensor_eq_of_center_components x
  intro a
  rw [finiteScalarCovariantTensor_chart g m f hf x (mem_extChartAt_source x) a]
  have h := representative_component_eq g m f hf u x (mem_extChartAt_source x) hjet a
  unfold SmoothScalarCovariantDerivatives.chartComponent at h
  rw [extChartAt_to_inv] at h
  exact h.symm

/-- On smooth inputs the new finite intrinsic tensor is exactly the
original pinned iterated covariant derivative. -/
theorem finiteScalarCovariantTensor_eq_smooth (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    finiteScalarCovariantTensor g m f (f.contMDiff.of_le (by simp)) x =
      iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) m x :=
  finiteScalarCovariantTensor_eq_of_jet g m f _ f x (fun _ _ => rfl)

end FiniteCovariantComponents
