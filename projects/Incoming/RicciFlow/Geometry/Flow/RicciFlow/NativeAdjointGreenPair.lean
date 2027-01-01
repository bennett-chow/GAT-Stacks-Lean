/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointSlices

/-! # Signed Green pairing for a prescribed adjoint density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- Slice a given adjoint before testing. The sign and the measure
are those of the physical first derivative pairing. -/
def nativeAdjointGreenPairContract (g : ℝ → Met) : Prop :=
  ∀ (ρ : ℝ → Sc) (b c : ℝ) (Z : ∀ x : M, TangentSpace I x)
    (W : ℝ → ∀ x : M, TangentSpace I x), nativeAdjointDynamics g ρ b c Z W →
    ∀ s ∈ Ioo b c, (∀ x, 0 < ρ s x) →
    let μ := riemannianVolumeMeasure I M (g s)
    ∀ k : Lp ℝ 2 μ, ⇑(ρ s) =ᵐ[μ] k →
    let ν := nativeRowMeasure μ k
    ∃ A : Vec, (∀ x, A x = W (c - s) x) ∧
      ∀ h : Sc, HasCompactSupport h →
      let y := fun x => h x * rowAdjointDivergence (g s) (ρ s) A x
      let z : M → ℝ := fun x => mfderiv I 𝓘(ℝ) h x (W (c - s) x)
      Integrable y ν ∧ (∫ x, z x ∂μ) = -(∫ x, y x ∂ν)

open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- Identify the negative weighted divergence by compact Green testing
of the supplied adjoint density, before choosing a scalar heat path. -/
theorem native_adjoint_green_pair (g : ℝ → Met) : nativeAdjointGreenPairContract g := by
  intro ρ b c Z W hw s hs hp μ k he ν
  have hr : c - s ∈ Ioo (0 : ℝ) (c - b) :=
    ⟨sub_pos.mpr hs.2, sub_lt_sub_left hs.1 c⟩
  have ha : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => (⟨x, W (c - s) x⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (hw.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hr, mem_univ x⟩))
  let A : Vec := ⟨W (c - s), ha⟩
  refine ⟨A, fun _ => rfl, ?_⟩
  intro h hh y z
  obtain ⟨_, hi, hg⟩ := compact_scalar_green (g s) A h hh
  have hrow := fisher_reweight μ k he hp y
  have hyr : (fun x => ρ s x * y x) = fun x => h x * divergenceG (g s) A x := by
    funext x
    unfold y rowAdjointDivergence
    rw [mul_left_comm, mul_inv_cancel_left₀ (hp x).ne']
  rw [hyr] at hrow
  refine ⟨hrow.1.mpr hi, ?_⟩
  rw [show (∫ x, y x ∂ν) = _ from hrow.2, ← hg]
  exact integral_congr_ae (ae_of_all _ fun x => (inner_gradFun_right (g s) h x (A x)).symm)

end DifferentialGeometry.PDE.RicciFlow
end
