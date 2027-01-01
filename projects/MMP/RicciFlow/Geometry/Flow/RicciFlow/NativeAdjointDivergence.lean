/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalPairBound

/-! # One adjoint density before all source clocks and tests -/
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

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- Keep the dynamics, terminal trace and endpoint energy for the very
density used in scalar testing. The time parameter of W is reverse lag. -/
def nativeAdjointDynamics (g : ℝ → SmoothRiemannianMetric I M) (ρ : ℝ → Sc)
    (b c : ℝ) (Z : ∀ x : M, TangentSpace I x) (W : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let X := fun t x => (ρ t x)⁻¹ • W (c - t) x
  let en := fun t => ∫ x, ρ t x * ambientGradientSquare (g t) (X t) x ∂μ t
  let source := ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) (c - b) ×ˢ univ) ∧
  nativeWeightedAdjointFieldContract (fun r => g (c - r))
    (fun r x => ρ (c - r) x) c (c - b) W ∧ nativeLocalCovectorTrace g ρ c X Z ∧
    ∀ s ∈ Ioo b c,
      let m := fun x => ρ s x * (g s).inner x (X s x) (X s x)
      (∀ x, (g s).inner x (X s x) (X s x) ≤ 1) ∧ Integrable m (μ s) ∧
      IntervalIntegrable en volume s c ∧
      (∫ x, m x ∂μ s) + 2 * (∫ r in s..c, en r) ≤ source ∧ source ≤ 1

/-- Bundle each interior slice before testing. The negative sign is
the physical weighted integration by parts sign. -/
def nativeAdjointDivergenceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (ρ : ℝ → Sc) (b c : ℝ), nativeProperCompactRow S ρ c (c - b) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∀ Z : ∀ x : M, TangentSpace I x,
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    ∃ W, nativeAdjointDynamics g ρ b c Z W ∧
    ∀ s ∈ Ioo b c, ∃ A : Vec, (∀ x, A x = W (c - s) x) ∧
      let F := rowAdjointDivergence (g s) (ρ s) A
      ∀ (h : Sc), HasCompactSupport h → ∀ u, nativeCompactHeatTrial S ρ s c h u →
        let f := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (u c) x)
        let l := fun x => ρ s x * h x * F x
        Integrable f (μ c) ∧ Integrable l (μ s) ∧
          (∫ x, f x ∂μ c) = -(∫ x, l x ∂μ s)

/-- Slice the same spacetime field before the scalar trial. Extensionality
identifies every representative returned by compact commutation. -/
theorem native_adjoint_divergence {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeAdjointDivergenceContract S := by
  intro ρ b c hrow g μ Z hz hu
  obtain ⟨w, _, W, hw, hp⟩ := hrow
  let Y := W ⟨Z, hz, hu⟩
  obtain ⟨hsm, hfield, htrace, he⟩ := hw ⟨Z, hz, hu⟩
  rw [sub_sub_cancel] at he
  refine ⟨Y, ⟨hsm, hfield, htrace, he⟩, ?_⟩
  intro s hs
  have hr : c - s ∈ Ioo (0 : ℝ) (c - b) :=
    ⟨sub_pos.mpr hs.2, sub_lt_sub_left hs.1 c⟩
  have ha : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => (⟨x, Y (c - s) x⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hr, mem_univ x⟩))
  let A : Vec := ⟨Y (c - s), ha⟩
  refine ⟨A, fun _ => rfl, ?_⟩
  generalize heq : c - s = r at *
  have hs' : s = c - r := by rw [← heq, sub_sub_cancel]
  clear heq
  subst s
  obtain ⟨_, _, _, htest⟩ := hp r hr
  intro F h hh u htr f l
  obtain ⟨B, hB, hi, hj, hf, hl⟩ := (htest h hh u htr).2.2.2.2 ⟨Z, hz, hu⟩
  have heq : B = A := by
    apply ContMDiffSection.ext
    exact hB
  subst B
  exact ⟨hi, hj, hf.trans hl⟩

end DifferentialGeometry.PDE.RicciFlow
end
