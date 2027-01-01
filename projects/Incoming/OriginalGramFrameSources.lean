/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGramFrame
import OriginalMatrixStepSources

/-! # Uniform chart bounds for geometric forms -/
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
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

open scoped Matrix.Norms.Elementwise
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- A single chart-independent estimate for the geometric
density error and the negative part of the perturbation. -/
def nativeFormStepContract (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] [FiniteDimensional ℂ E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ (k : ℕ) (L a : ℝ), 0 < a → ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ (U : Set E), IsOpen U → ∀ (p : E → M) (b : E → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
    let G := fun (η : DifferentialForm 𝓘(ℝ, E) M 2) y => gram (b y) (η (p y)) (J (p y))
    ∀ h Ω V : DifferentialForm 𝓘(ℝ, E) M 2, IsReal11 Ω → (∀ x, PosAt Ω x) →
      nativeJetBound U L k (G h) → nativeJetBound U L k (G Ω) → nativeJetBound U L k (G V) →
      (∀ y ∈ U, a ≤ (G h y).det ∧ a ≤ (G Ω y).det) →
      (∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) (p y),
        -C * Ω (p y) ![v, J (p y) v] ≤ V (p y) ![v, J (p y) v]) ∧
      ∀ s ∈ Icc (0 : ℝ) d, nativeJetBound U (C * s ^ 2) k (fun y =>
        volumeRatio (Ω + s • V) h (p y) - volumeRatio Ω h (p y) -
          s * (volumeRatio Ω h (p y) * relTrace Ω V (p y)))

open private jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private gram_line from RicciFlow.Geometry.Flow.RicciFlow.NativeGramFrame
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

omit [Nontrivial E] in
private theorem gram_density (h Ω : DifferentialForm II M 2) (x : M) (b : Frame) :
    volumeRatio Ω h x =
      Real.sqrt ((gram b (Ω x) (JJ x)).det / (gram b (h x) (JJ x)).det) := by
  rw [volumeRatio, twistedGram_eq_gram, twistedGram_eq_gram]
  exact congrArg Real.sqrt
    (gram_det_ratio_basis (V := E) (Module.finBasis ℝ E) b (Ω x) (h x) (JJ x)).symm

omit [Nontrivial E] [FiniteDimensional ℂ E] in
private theorem gram_positive (Ω : DifferentialForm II M 2) (ho : IsReal11 Ω)
    (x : M) (hp : PosAt Ω x) (b : Frame) : (gram b (Ω x) (JJ x)).PosDef :=
  gram_posDef _ _ _ (canonicalRealTangentJ_sq x) (ho x) hp

omit [Nontrivial E] in
private theorem gram_rel (Ω V : DifferentialForm II M 2) (ho : IsReal11 Ω)
    (x : M) (hp : PosAt Ω x) (b : Frame) :
    relTrace Ω V x = ((gram b (Ω x) (JJ x))⁻¹ * gram b (V x) (JJ x)).trace / 2 := by
  rw [relTrace, twistedGram_eq_gram, twistedGram_eq_gram]
  exact congrArg (· / 2) (native_gram_frame (V := E) (Module.finBasis ℝ E) b (Ω x) (V x)
    (JJ x) (gram_positive Ω ho x hp _).det_pos (gram_positive Ω ho x hp b).det_pos)

omit [Nontrivial E] [FiniteDimensional ℂ E] in
private theorem gram_update (Ω V : DifferentialForm II M 2) (x : M) (b : Frame) (s : ℝ) :
    gram b ((Ω + s • V) x) (JJ x) =
      gram b (Ω x) (JJ x) + s • gram b (V x) (JJ x) := by
  exact gram_line (V := E) b (Ω x) (V x) (JJ x) s

/-- Control the original density and tangent quadratic form
without requiring a single global coordinate system. -/
theorem native_form_step : nativeFormStepContract E M := by
  intro k L a ha
  obtain ⟨C, d, hc, hd, hb⟩ := native_bounded_ratio E (Module.finrank ℝ E) k L a ha
  refine ⟨C, d, hc, hd, ?_⟩
  intro U hu p b G h Ω V ho hp hH hA hB hdet
  obtain ⟨hlo, herr⟩ := hb U hu (G h) (G Ω) (G V) hH hA hB
    (fun y hy => ⟨(hdet y hy).1, (hdet y hy).2, gram_positive Ω ho _ (hp _) (b y)⟩)
  constructor
  · intro y hy v
    have hv := hlo y hy ((b y).equivFun v)
    unfold G at hv
    have hl (η : DifferentialForm II M 2) := dotProduct_gram_mulVec (V := E) (b y)
      (η (p y)) (JJ (p y)) ((b y).equivFun v)
    rw [hl Ω, hl V, (b y).equivFun.symm_apply_apply v] at hv
    exact hv
  · intro s hs
    refine jet_congr hu (herr s hs) ?_
    intro y _
    dsimp only [G]
    rw [gram_density h (Ω + s • V) (p y) (b y), gram_update,
      gram_density h Ω (p y) (b y), gram_rel Ω V ho (p y) (hp _) (b y)]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_form_step))

end DifferentialGeometry.PDE.RicciFlow
end
