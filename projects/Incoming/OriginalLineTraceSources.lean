/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLineTrace
import OriginalGramJetsSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Levi-Civita Laplacian in the original charts -/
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
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

/-- Pointwise identity for the actual metric and any smooth
scalar. The chart frame is normalized at the evaluation point. -/
def nativeChartLaplacianContract : Prop :=
  ∀ (Ω : DifferentialForm II M 2) (ho : IsReal11 Ω) (hp : ∀ y, PosAt Ω y),
    DifferentialForm.exteriorDerivative Ω = 0 →
    let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hp
    ∀ (w : Sc) (x : M), let c := chartAt E x
    ∀ z ∈ c.target, ∀ d : Frame, Matrix.of (fun i j =>
      DifferentialForm.chartPullback c Ω z ![d i, Complex.I • d j]) = 1 →
      nativeMetricTrace d z (w ∘ c.symm) = -(ΔG g w (c.symm z))

open private chart_frames chart_gram_eq from OriginalBallAtlasSources

omit [Nontrivial E] [CompactSpace M] [ConnectedSpace M] in
/-- The physical trace may be computed in the image of d under
the inverse chart derivative. Its metric Gram matrix is the identity. -/
theorem native_chart_laplacian : nativeChartLaplacianContract (E := E) (M := M) := by
  intro Ω ho hp hc g w x c z hz d hd
  let y := c.symm z
  let η := manifoldDdc JJ w w.contMDiff
  obtain ⟨G, hg, hpos, _⟩ := native_chart_connection Ω ho hp hc x
  have hgram : Matrix.of (fun i j => G z (d i) (d j)) = 1 := by simpa only [hg] using hd
  have hh : CanonicalKahler.Hermitian g :=
    metricOfPositiveReal11Form_J_isometry JJ Ω canonicalRealTangentJ_sq ho hp
  have hform : canonicalFundamentalForm g = Ω :=
    (canonicalFundamentalForm_unique g hh Ω
      (metricOfPositiveReal11Form_inverse_form JJ Ω canonicalRealTangentJ_sq ho hp)).symm
  have he : DifferentialForm.exteriorDerivative (canonicalDC w) = η := by
    unfold η manifoldDdc
    rw [eq_manifoldDc_of_apply JJ w.contMDiff (canonicalDC_apply w)]
  have hl := covariantLaplacian_canonicalDC g hh (hform.symm ▸ hc) w y
  have hΔ : laplacian (LeviCivita g) g w y = ΔG g w y := laplacian_levi_eq g w.contMDiff y
  obtain ⟨b, hb⟩ := chart_frames x d
  have hm : MixedTrace.metricGram g y (b z) = 1 := by
    refine Eq.trans ?_ ((chart_gram_eq x d b hb Ω z hz).trans hd)
    ext i j
    rw [gram_apply (V := E) (b z) (Ω (c.symm z)) (JJ (c.symm z))]
    exact metricOfPositiveReal11Form_inner JJ Ω canonicalRealTangentJ_sq ho hp y _ _
  have ha : MixedTrace.formGram η y (b z) = Matrix.of (fun i j =>
      DifferentialForm.chartPullback c η z ![d i, Complex.I • d j]) := by
    refine Eq.trans ?_ (chart_gram_eq x d b hb η z hz)
    ext i j
    rw [gram_apply (V := E) (b z) (η (c.symm z)) (JJ (c.symm z))]
    rfl
  rw [hΔ, he, MixedTrace.complexTrace_eq_inverseGram g η
    (isReal11_manifoldDdc w.contMDiff) y (b z), hm, inv_one, one_mul, ha] at hl
  change _ = -(ΔG g w y)
  rw [hl]
  refine native_line_trace E (G z) _ d _ _ z (hpos.1.2.2.1 z hz)
    (hpos.1.2.2.2.1 z hz) hgram ?_
  intro i
  exact (native_chart_ddc x w z hz).2 (d i)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_laplacian))

end DifferentialGeometry.PDE.RicciFlow
end
