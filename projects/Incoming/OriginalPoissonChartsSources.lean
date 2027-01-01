/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts
import OriginalGramFrameSources

/-! # From chart bounds to the fixed-class step estimates -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

open scoped Matrix.Norms.Elementwise
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- A priori chart bounds for actual positive metrics and their
linear Poisson solutions. There is no step, next metric, or
determinant remainder in these data. -/
def nativePoissonChartEstimates (h θ : DifferentialForm II M 2) (B : Sc) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  let A := volumeRatio θ h
  let V := fun w : Sc => manifoldDdc J w w.contMDiff
  ∃ (N : ℕ) (U : Fin N → Set E) (p : Fin N → E → M) (b : Fin N → E → Frame)
      (β S L : ℝ), 0 < β ∧ (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i y, y ∈ U i ∧ p i y = x) ∧
      (∀ x, β ≤ A x ∧ β ≤ B x) ∧ nativeCoverJets U p A S ∧ nativeCoverJets U p B S ∧
      let W := fun (η : DifferentialForm II M 2) (i : Fin N) y =>
        gram (b i y) (η (p i y)) (J (p i y))
      (∀ i, nativeJetBound (U i) L 3 (W h i) ∧ ∀ y ∈ U i, β ≤ (W h i y).det) ∧
      ∀ u : Sc,
        let Ω := θ + V u
        ∀ (ho : IsReal11 Ω) (hop : ∀ x, PosAt Ω x),
        let G := volumeRatio Ω h
        let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hop
        let ν := riemannianVolumeMeasure II M g
        (∀ x, β / 2 ≤ G x) → nativeCoverJets U p G (S + 1) →
        ∀ w : Sc, (∫ x, w x ∂ν) = 0 →
          (∀ x, ΔG g w x = 2 * (B x - A x) / G x) →
          ∀ i, nativeJetBound (U i) L 3 (W Ω i) ∧ nativeJetBound (U i) L 3 (W (V w) i)

/-- In particular the chart estimates suffice in the original
finite Poisson construction for the same B. -/
def nativeChartStepControlContract (h θ : DifferentialForm II M 2) (B : Sc) : Prop :=
  nativePoissonChartEstimates h θ B → nativePoissonStepControl h θ B

open private gram_density gram_positive from OriginalGramFrameSources

private theorem chart_det_floor {β x y : ℝ} (hb : 0 < β) (hx : 0 < x) (hy : β ≤ y)
    (h : β / 2 ≤ Real.sqrt (x / y)) : (β / 2) ^ 2 * β ≤ x := by
  have h₁ := pow_le_pow_left₀ (half_pos hb).le h 2
  have hp := hb.trans_le hy
  rw [Real.sq_sqrt (div_pos hx hp).le] at h₁
  exact (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans ((le_div_iff₀ hp).mp h₁)

omit [ConnectedSpace M] in
/-- Use one third-order error predicate on the original compact carrier,
including all the charts needed to cover every tangent space. -/
theorem native_chart_step_control (h θ : DifferentialForm II M 2) (B : Sc) :
    nativeChartStepControlContract h θ B := by
  intro hdata
  obtain ⟨N, U, p, b, β, S, L, hb, hu, hp, hβ, hA, hB, hH, hsolve⟩ := hdata
  obtain ⟨hz, hadd, hsup, htrack⟩ := native_poisson_charts U p hu hp
  let a := min β ((β / 2) ^ 2 * β)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C, d, hc, hd, hstep⟩ := native_form_step (E := E) (M := M) 3 L a ha
  refine ⟨nativeCoverJets U p, min 1 (β / 2), C, d, by positivity, hc, hd, hz, hadd, hsup, ?_⟩
  intro t ht u Ω ho hop G g ν e he herr w hw hΔ
  obtain ⟨hlo, hg⟩ := htrack (volumeRatio θ h) B G S β t e hβ hA hB ht he herr
  have hjet := hsolve u ho hop hlo hg w hw hΔ
  let V := manifoldDdc (canonicalRealTangentJ (E := E) (M := M)) w w.contMDiff
  have hchart (i : Fin N) := hstep (U i) (hu i) (p i) (b i) h Ω V ho hop
    (hH i).1 (hjet i).1 (hjet i).2 (by
      intro y hy
      have hdet := (hH i).2 y hy
      refine ⟨(min_le_left _ _).trans hdet, (min_le_right _ _).trans ?_⟩
      refine chart_det_floor hb (gram_positive Ω ho (p i y) (hop _) (b i y)).det_pos hdet ?_
      rw [← gram_density h Ω (p i y) (b i y)]
      exact hlo _)
  constructor
  · intro x
    obtain ⟨i, y, hy, rfl⟩ := hp x
    exact (hchart i).1 y hy
  · intro s hs _ i
    exact (hchart i).2 s ⟨hs.1.le, hs.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_step_control))

end DifferentialGeometry.PDE.RicciFlow
end
