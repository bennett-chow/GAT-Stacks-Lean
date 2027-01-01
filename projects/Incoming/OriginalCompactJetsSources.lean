/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets
import OriginalPoissonChartsSources

/-! # The fixed inputs on a smooth atlas -/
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

/-- Uniform geometric estimates for a given atlas, stated for
existing positive metrics and mean-zero Poisson solutions only. -/
def nativePoissonApriori (h θ : DifferentialForm II M 2) (B : Sc) {N : ℕ}
    (U : Fin N → Set E) (p : Fin N → E → M) (b : Fin N → E → Frame) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  let A := volumeRatio θ h
  let V := fun w : Sc => manifoldDdc J w w.contMDiff
  let W := fun (η : DifferentialForm II M 2) (i : Fin N) y =>
    gram (b i y) (η (p i y)) (J (p i y))
  ∀ β S : ℝ, 0 < β → 0 < S → ∃ L : ℝ, ∀ u : Sc,
    let Ω := θ + V u
    ∀ (ho : IsReal11 Ω) (hop : ∀ x, PosAt Ω x),
    let G := volumeRatio Ω h
    let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hop
    let ν := riemannianVolumeMeasure II M g
    (∀ x, β ≤ G x) → nativeCoverJets U p G S →
    ∀ w : Sc, (∫ x, w x ∂ν) = 0 →
      (∀ x, ΔG g w x = 2 * (B x - A x) / G x) →
      ∀ i, nativeJetBound (U i) L 3 (W Ω i) ∧ nativeJetBound (U i) L 3 (W (V w) i)

/-- The fixed reference, target and background need only be
smooth and positive on the original compact carrier. -/
def nativeFixedChartControlContract (h θ : DifferentialForm II M 2) (B : Sc) : Prop :=
  IsReal11 h → (∀ x, PosAt h x) → IsReal11 θ → (∀ x, PosAt θ x) → (∀ x, 0 < B x) →
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ {N : ℕ} (U : Fin N → Set E) (p : Fin N → E → M) (b : Fin N → E → Frame),
    (∀ i, IsOpen (U i)) → (∀ i, IsCompact (closure (U i))) →
    (∀ x, ∃ i y, y ∈ U i ∧ p i y = x) →
    (∀ i, ∀ y ∈ closure (U i), ContDiffAt ℝ ∞ (B ∘ p i) y) →
    (∀ η : DifferentialForm II M 2, ∀ i, ∀ y ∈ closure (U i),
      ContDiffAt ℝ ∞ (fun z => gram (b i z) (η (p i z)) (J (p i z))) y) →
    nativePoissonApriori h θ B U p b → nativePoissonStepControl h θ B

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private gram_density gram_positive from OriginalGramFrameSources

private theorem reciprocal_floor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} {U : Fin N → Set F} (hu : ∀ i, IsOpen (U i))
    (hk : ∀ i, IsCompact (closure (U i))) (f : Fin N → F → ℝ)
    (hs : ∀ i, ∀ y ∈ closure (U i), ContDiffAt ℝ ∞ (f i) y)
    (hp : ∀ i y, 0 < f i y) :
    ∀ᶠ S : ℝ in atTop, ∀ i, ∀ y ∈ U i, S⁻¹ ≤ f i y := by
  have hi := native_compact_jets 0 U (fun i y => (f i y)⁻¹) hu hk
    (fun i y hy => (hs i y hy).inv (hp i y).ne')
  filter_upwards [hi, eventually_gt_atTop (0 : ℝ)] with S h hS
  intro i y hy
  have h₁ : ‖(f i y)⁻¹‖ ≤ S := (h i).2.1 y hy
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp i y))] at h₁
  exact (inv_le_comm₀ hS (hp i y)).mpr h₁

omit [ConnectedSpace M] in
/-- Obtain the fixed bounds on the same charts used for the linear and
metric a priori estimates, then invoke the finite-step control lemma. -/
theorem native_fixed_chart_control (h θ : DifferentialForm II M 2) (B : Sc) :
    nativeFixedChartControlContract h θ B := by
  intro hh hhp ht htp hb J N U p b hu hk hp hB hW hest
  let W (η : DifferentialForm II M 2) (i : Fin N) y :=
    gram (b i y) (η (p i y)) (J (p i y))
  let D (η : DifferentialForm II M 2) (i : Fin N) y := (W η i y).det
  let A := volumeRatio θ h
  have hd (η : DifferentialForm II M 2) (i : Fin N) (y) (hy : y ∈ closure (U i)) :
      ContDiffAt ℝ ∞ (D η i) y :=
    Matrix.contDiff_det.contDiffAt.comp y (hW η i y hy)
  have h₁ (i : Fin N) y : 0 < D h i y :=
    (gram_positive h hh _ (hhp _) (b i y)).det_pos
  have h₂ (i : Fin N) y : 0 < D θ i y :=
    (gram_positive θ ht _ (htp _) (b i y)).det_pos
  have hA (i : Fin N) (y) (hy : y ∈ closure (U i)) :
      ContDiffAt ℝ ∞ (A ∘ p i) y := by
    have he : A ∘ p i = fun z => Real.sqrt (D θ i z / D h i z) := by
      funext z
      exact gram_density h θ _ (b i z)
    rw [he]
    exact ((hd θ i y hy).div (hd h i y hy) (h₁ i y).ne').sqrt
      (div_pos (h₂ i y) (h₁ i y)).ne'
  have hpos (i : Fin N) y : 0 < (A ∘ p i) y := by
    change 0 < volumeRatio θ h (p i y)
    rw [gram_density h θ _ (b i y)]
    exact Real.sqrt_pos.mpr (div_pos (h₂ i y) (h₁ i y))
  obtain ⟨S, hS, hfa, hfb, hfd, hja, hjb, hjh⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((reciprocal_floor hu hk _ hA hpos).and
      ((reciprocal_floor hu hk _ hB (fun i y => hb (p i y))).and
      ((reciprocal_floor hu hk _ (hd h) h₁).and
      ((native_compact_jets 3 U _ hu hk hA).and
      ((native_compact_jets 3 U _ hu hk hB).and
        (native_compact_jets 3 U (W h) hu hk (hW h)))))))).exists
  have hs := inv_pos.mpr hS
  obtain ⟨L, hl⟩ := hest (S⁻¹ / 2) (S + 1) (half_pos hs) (by positivity)
  apply native_chart_step_control
  refine ⟨N, U, p, b, S⁻¹, S, max S L, hs, hu, hp, ?_, hja, hjb, ?_, ?_⟩
  · intro x
    obtain ⟨i, y, hy, rfl⟩ := hp x
    exact ⟨hfa i y hy, hfb i y hy⟩
  · exact fun i => ⟨jet_mono (hjh i) (le_max_left _ _), hfd i⟩
  · intro u Ω ho hop G g ν hlow hg w hw hΔ i
    obtain ⟨hΩ, hv⟩ := hl u ho hop hlow hg w hw hΔ i
    exact ⟨jet_mono hΩ (le_max_right _ _), jet_mono hv (le_max_right _ _)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_chart_control))

end DifferentialGeometry.PDE.RicciFlow
end
