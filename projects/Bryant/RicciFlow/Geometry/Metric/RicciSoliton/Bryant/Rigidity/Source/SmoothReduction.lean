/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ScalarPositivity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.IntrinsicEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GeometricModel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.MatchedEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawInputs

/-! # The weak spherical-end and linear inputs, and the physical normalization

The geometric estimate is the spherical case of Bamler–Chow–Deng–Ma–Zhang, Proposition 3.8,
Lemma 3.14 and Propositions 3.16 and 3.24, in Law's fixed normal-flow coordinates.
Law, Section 2.1, Proposition 3.1, Theorem 3.2 and Lemma 3.7 supply the linear input.
The weighted decay is modulo the Ricci tensor. No nullity assertion is used.
-/

open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Zeroth-order estimates in a single normal-flow chart. -/
structure SphericalLevelBounds (C : NormalEndChart g f) : Prop where
  uniform_round : C.UniformRoundLimit
  scalar_leading : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ))
  volume_growth : ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop,
    (riemannianVolumeMeasure (I := I₄) (M := M) g).real {p | f p ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ 3

/-- External end estimates. Derivatives of curvature are covariant and the derivatives of
the normalized induced level metric are taken at fixed potential height. -/
structure IntrinsicSphericalEndEstimates (C : NormalEndChart g f) : Prop
    extends SphericalLevelBounds C where
  angular_jets : C.BoundedAngularMetricJets
  curvature : C.ScaledCurvatureEstimates

/-- Derived estimates used by the coordinate proof. -/
structure SphericalEndBounds (C : NormalEndChart g f) : Prop extends SphericalLevelBounds C where
  gram_jets : PolynomialJetGrowth C.gram
  ricci_decay : ∃ K ≥ 0, ∀ᶠ x in L∞,
    normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) ≤ K / ‖x‖ ^ 2

theorem IntrinsicSphericalEndEstimates.toBounds {C : NormalEndChart g f}
    (h : IntrinsicSphericalEndEstimates C) (hs : PositiveSolitonChart g f) : SphericalEndBounds C :=
  { h.toSphericalLevelBounds with
    gram_jets := C.polynomialGram_of_intrinsic hs h.uniform_round h.angular_jets
      (h.curvature.intrinsic C) h.scalar_leading
    ricci_decay := h.curvature.ricci_decay C }

/-- The spherical-end input selects one normal-flow chart for each Hamilton normalization.
The linear input below is applied on this particular chart. -/
structure SmoothSphericalEndInput (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) where
  raw : SmoothCylindricalModel g f →
    (∀ᶠ x in cocompact M, 0 < metricScalarAt g x) ∧ Tendsto f (cocompact M) atTop
  normalized : SmoothCylindricalModel g f → ∀ (p : M) (C : ℝ) (hC : 0 < C),
    (∀ x, f p ≤ f x) → (∀ x, hamiltonEnergy g f x = C) →
    {E : NormalEndChart (scaleMetric C hC g) (f - ContMDiffMap.const (f p)) //
      IntrinsicSphericalEndEstimates E}

/-- Law's six fields and their strain stability on the chart supplied by the geometry input. -/
def SmoothLawInput (G : SmoothSphericalEndInput g f) : Prop :=
  ∀ (H : SmoothCylindricalModel g f) (p : M) (C : ℝ) (hC : 0 < C)
    (hp : ∀ x, f p ≤ f x) (he : ∀ x, hamiltonEnergy g f x = C),
    LawStrainStability (scaleMetric C hC g) (f - ContMDiffMap.const (f p)) ∧
      SixLawRotations (G.normalized H p C hC hp he).val

/-- Exact identification on the original scale, with the same diffeomorphism for the tensor
and potential and the Hamilton constant evaluated at every point. -/
def IsBryantUpToScale (m : BryantModel) (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) :
    Prop :=
  ∃ (p : M) (C : ℝ) (hC : 0 < C) (T : M ≃ₘ⟮I₄, I₄⟯ Euc 4), (∀ x, f p ≤ f x) ∧
    (∀ x, hamiltonEnergy g f x = C) ∧
    Diffeomorph.pullbackMetricCross m.metric T = scaleMetric C hC g ∧
      ∀ x, m.potential (T x) = f x - f p

/-- From scalar isotropy and small tangential Ricci shear, the full normalized identification
uses only mass rigidity and the radial Bryant reference. -/
theorem SphericalEndBounds.identifies {E : NormalEndChart g f} (h : SphericalEndBounds E)
    (m : BryantModel) (hPM : SmoothPositiveMassRigidity M) (hsol : NormalizedSmoothSoliton g f)
    (hiso : ShellJetDecay (fun x => metricScalarAt g (E.chart x) - E.rayScalar ‖x‖))
    (hshear : E.TangentialRicciSmall) : Identifies g f m.metric m.potential := by
  obtain ⟨c, hc⟩ := E.exists_bryant_matchedEnd m hsol.toChart h.uniform_round h.gram_jets
    h.scalar_leading hiso hshear
  exact m.smoothCriterion hPM g f hsol c hc

/-- Raw source data and the spherical-end input produce the Hamilton scale and normalized
soliton on the original space. The selected chart uses these same witnesses. -/
theorem SmoothCylindricalModel.normalize_with_end (H : SmoothCylindricalModel g f)
    (G : SmoothSphericalEndInput g f) :
    ∃ (p : M) (C : ℝ) (hC : 0 < C) (hp : ∀ x, f p ≤ f x) (he : ∀ x, hamiltonEnergy g f x = C),
      NormalizedSmoothSoliton (scaleMetric C hC g) (f - ContMDiffMap.const (f p)) ∧
      SphericalEndBounds (G.normalized H p C hC hp he).val := by
  let : ConnectedSpace M := H.connected
  let : NoncompactSpace M := H.noncompact
  obtain ⟨hR, hco⟩ := G.raw H
  obtain ⟨p, C, hC, hp, he, hnorm⟩ := exists_normalized_steady H.complete H.steady
    (positive_scalar_of_positive_end H.steady hR) hco
  exact ⟨p, C, hC, hp, he, hnorm, (G.normalized H p C hC hp he).property.toBounds hnorm.toChart⟩

end BryantBlueprint
