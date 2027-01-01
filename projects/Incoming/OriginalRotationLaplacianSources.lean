/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRotationLaplacian
import OriginalAdjointPinchingSources

/-! # Exact scalar pairing rate after rotation -/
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

/-- Rotating the density at each fixed point preserves the exact rate
for every later scalar caloric path. -/
def nativeRotatedPairRateContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ a T : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    ∀ (ρ : ℝ → Sc) (b c : ℝ), a < b → b < c → c < T →
    ∀ Z W, nativeAdjointDynamics g ρ b c Z W → nativeExactPairRate g c (c - b) W →
    nativeExactPairRate g c (c - b) (fun r x => ComplexManifold.canonicalRealTangentJ x (W r x))

open private differential_rate pair_rate_algebra from
  RicciFlow.Geometry.Flow.RicciFlow.NativeExactPairRate

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- At fixed x the rotation is time independent. Commuting both spatial
operators therefore suffices even for the time dependent adjoint. -/
theorem native_rotated_pair_rate {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRotatedPairRateContract S := by
  intro a T hg g ρ b c hb hbc hc Z W hw hr
  unfold nativeExactPairRate
  intro Y L J
  have hY (t) (ht : t ∈ J) (x : M) : HasDerivAt (fun s => Y s x)
      (-L t (Y t) x + ricciSharp (g t) x (Y t x) + metricScalarAt (g t) x • Y t x) t := by
    have ht' : t ∈ Ioo b c := by simpa only [J, sub_sub_cancel] using ht
    have hk := (hg.2 b c hb hbc hc).1.1 t ht'
    have hlag : c - t ∈ Ioo (0 : ℝ) (c - b) :=
      ⟨sub_pos.mpr ht'.2, sub_lt_sub_left ht'.1 c⟩
    have hv : ContMDiff II (ModelWithCorners.prod II II) ∞
        (fun y : M => (⟨y, W (c - t) y⟩ : TangentBundle II M)) :=
      contMDiffOn_univ.mp (hw.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨hlag, mem_univ y⟩))
    obtain ⟨hl, hr'⟩ := native_rotation_laplacian (g t) hk (W (c - t)) hv x
    have h := (ComplexManifold.canonicalRealTangentJ x).hasFDerivAt.comp_hasDerivAt t
      (hr.1 t ht x)
    dsimp only [Y, L]
    rw [hl, hr']
    refine h.congr_deriv ?_
    let R := ComplexManifold.canonicalRealTangentJ (E := E) x
    change R (-L t (W (c - t)) x + ricciSharp (g t) x (W (c - t) x) +
      metricScalarAt (g t) x • W (c - t) x) = _
    rw [map_add, map_add, map_neg, map_smul]
  refine ⟨hY, ?_⟩
  intro U ho hU u hu hheat t ht x B P
  have he := (differential_rate g U ho u hu hheat t ht x).clm_apply (hY t (hU ht) x)
  exact he.congr_deriv (pair_rate_algebra (g t) (u t) x (Y t x) (L t (Y t) x))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_rotated_pair_rate))

end DifferentialGeometry.PDE.RicciFlow
end
