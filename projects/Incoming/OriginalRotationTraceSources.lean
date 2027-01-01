/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRotationTrace
import OriginalRotationLaplacianSources

/-! # Rotation with physical trace and mass control -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- No new field is chosen. Rotate before any scalar test, with uniform
density control for removing the boundary on each interior window. -/
def nativeRotatedAdjointContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    ∀ ρ, nativeFisherFamily S a T B K₀ d ρ →
    ∀ b c : ℝ, a < b → b < c → c < T →
    ∀ Z W, nativeAdjointDynamics g ρ b c Z W → nativeExactPairRate g c (c - b) W →
    let J := fun x : M => ComplexManifold.canonicalRealTangentJ x
    let Y := fun r x => J x (W r x)
    let X := fun t x => (ρ t x)⁻¹ • Y (c - t) x
    ContMDiffOn PP (ModelWithCorners.prod II II) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle II M))
        (Ioo (0 : ℝ) (c - b) ×ˢ univ) ∧
      nativeExactPairRate g c (c - b) Y ∧
      nativeLocalCovectorTrace g ρ c X (fun x => J x (Z x)) ∧
      ∀ t ∈ Ioo b c, ∀ x, (g t).inner x (X t x) (X t x) ≤ 1 ∧
        (g t).inner x (Y (c - t) x) (Y (c - t) x) ≤ ρ t x ^ 2

open private density_length from OriginalAdjointGreenPairSources

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The normalized rotated density is the rotation of the original
normalized field, including in the weak terminal trace. -/
theorem native_rotated_adjoint {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRotatedAdjointContract S := by
  intro a T B K₀ d hg g ρ hf b c hb hbc hc Z W hw hr J Y X
  have he : X = fun t x => J x ((ρ t x)⁻¹ • W (c - t) x) := by
    funext t x
    exact (map_smul (J x) (ρ t x)⁻¹ (W (c - t) x)).symm
  refine ⟨?_, native_rotated_pair_rate S a T hg ρ b c hb hbc hc Z W hw hr, ?_, ?_⟩
  · have hJ := (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun
    have hπ : ContMDiff PP II ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
    exact (hJ.comp hπ).contMDiffOn.clm_bundle_apply hw.1
  · rw [he]
    exact native_rotation_trace g ρ c _ Z hw.2.2.1
  intro t ht x
  have hk := (hg.2 b c hb hbc hc).1.1 t ht
  have hp := ((hf.2.1 t ⟨hb.trans ht.1, ht.2.trans hc⟩).2 x).1.1
  have hx : (g t).inner x (X t x) (X t x) ≤ 1 := by
    rw [he]
    exact (hk.1 x _ _).le.trans ((hw.2.2.2 t ht).1 x)
  exact ⟨hx, density_length (g t) x (Y (c - t) x) (ρ t x) hp hx⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_rotated_adjoint))

end DifferentialGeometry.PDE.RicciFlow
end
