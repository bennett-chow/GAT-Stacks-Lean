/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapOperations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite smooth coordinates and their Euclidean pairing

Finite families of existing smooth scalar functions reconstruct actual Euclidean-valued
continuous maps. Their scalar pairing with a Euclidean parameter is jointly continuous
in the full smooth scalar topology.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace SmoothMapTopology

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Reconstruct the actual Euclidean-valued continuous map from its smooth coordinates. -/
def toEuclidean (f : ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : C(M, EuclideanSpace ℝ ι) :=
  ⟨fun x => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm (fun i => f i x),
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous.comp
      (continuous_pi fun i => (f i).contMDiff.continuous)⟩

/-- Reconstruction has literally the supplied coordinate values. -/
@[simp] theorem toEuclidean_apply (f : ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (i : ι) :
    toEuclidean f x i = f i x := rfl

/-- Euclidean reconstruction is continuous from the finite smooth-coordinate product to C0. -/
theorem continuous_toEuclidean [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] :
    Continuous (toEuclidean (E := E) (M := M) (ι := ι)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  dsimp only [toEuclidean, ContinuousMap.coe_mk, Function.uncurry]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous.comp
    (continuous_pi fun i => (SmoothMapTopology.continuous_eval (E := E) (M := M)).comp
      (f := fun z : (ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) × M => (z.1 i, z.2))
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd))

variable [Fintype ι]

/-- Pair a Euclidean vector with a finite smooth-coordinate family. -/
def pairing (c : EuclideanSpace ℝ ι) (f : ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ∑ i, c i • f i

/-- The bundled smooth pairing agrees with the genuine Euclidean inner product. -/
theorem pairing_apply (c : EuclideanSpace ℝ ι) (f : ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    pairing c f x = ⟪c, toEuclidean f x⟫_ℝ := by
  simp only [pairing, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  change (∑ i, c i • f i) x = ∑ i, f i x * c i
  change (ContMDiffMap.coeFnLinearMap (∑ i, c i • f i)) x = _
  rw [map_sum]
  simp [ContMDiffMap.coeFnLinearMap, mul_comm]
  rfl

/-- The scalar pairing is jointly continuous in all compact smooth jets. -/
theorem continuous_pairing :
    Continuous (fun z : EuclideanSpace ℝ ι × (ι → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) =>
      pairing z.1 z.2) := by
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : ι => ℝ)).continuous).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd)

end SmoothMapTopology
