/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVectorGreen

/-! # Compact transfer on the physical time derivative of the exact differential -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The density appears undifferentiated in both error terms. -/
def nativeExactPairGreenContract (g : ℝ → SmoothRiemannianMetric I M)
    (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) →
  nativeExactPairRate g c T W →
  ∀ U : Set ℝ, IsOpen U → U ⊆ Ioo (c - T) c →
    ∀ u : ℝ → C^∞⟮I, M; ℝ⟯,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun s => u s x) (ΔG (g t) (u t) x) t) →
    ∀ t ∈ U, ∀ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ →
      let μ := riemannianVolumeMeasure I M (g t)
      let B := fun y => gradFun (g t) (u t) y
      let P : ℝ → M → ℝ := fun s x => mfderiv I 𝓘(ℝ) (u s) x (W (c - s) x)
      let F := fun x => χ x * (deriv (fun s => P s x) t - metricScalarAt (g t) x * P t x) +
        (ΔG (g t) χ x * P t x + 2 * (g t).inner x
          ((LeviCivita (g t)).toFun B x (gradFun (g t) χ x)) (W (c - t) x))
      Integrable F μ ∧ (∫ x, F x ∂μ) = 0

/-- Transfer the physical derivative with the full scalar curvature correction. -/
theorem native_exact_pair_green (g : ℝ → SmoothRiemannianMetric I M) (c T : ℝ)
    (W : ℝ → ∀ x : M, TangentSpace I x) : nativeExactPairGreenContract g c T W := by
  intro hw hr U ho hU u hu hd t ht χ hχ μ B P F
  have ht' := hU ht
  have hlag : c - t ∈ Ioo (0 : ℝ) T := ⟨by linarith only [ht'.2], by linarith only [ht'.1]⟩
  have hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (⟨y, W (c - t) y⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hlag, mem_univ y⟩))
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨W (c - t), hs⟩
  let L := rawBundleConnLap (g t) (LeviCivita (g t))
  have he : F = fun x => χ x * ((g t).inner x (L B x) (V x) - (g t).inner x (B x) (L V x)) +
      (ΔG (g t) χ x * (g t).inner x (B x) (V x) +
        2 * (g t).inner x ((LeviCivita (g t)).toFun B x (gradFun (g t) χ x)) (V x)) := by
    funext x
    have eq : deriv (fun s => P s x) t = (g t).inner x (L B x) (V x) -
        (g t).inner x (B x) (L V x) + metricScalarAt (g t) x * P t x :=
      (hr.2 U ho hU u hu hd t ht x).deriv
    have hP : P t x = (g t).inner x (B x) (V x) :=
      (inner_gradFun (g t) (u t) x (V x)).symm
    dsimp only [F]
    rw [eq, add_sub_cancel_right, hP]
    rfl
  rw [he]
  exact native_vector_green (g t) χ hχ (gradG (g t) (u t)) V

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_exact_pair_green))


end DifferentialGeometry.PDE.RicciFlow
end
