/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CohomologicalTrace
import RicciFlow.Analysis.Complex.NativeMixedPowerExpansion
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogProfile

/-! # Zero exceptional intersection by logarithmic regularization -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
local notation "Sc" => C^∞⟮I, G; ℝ⟯

/-- Logarithmic differentiation on the actual positive locus. The
right hand side uses the square of the same L and no cut across zeros. -/
def LogCurvature (L : Sc) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ f : Sc, (∀ x, f x = Real.log (δ + Real.exp (1 - L x))) →
    let Q := differentialWedge L (manifoldDc J L L.contMDiff)
    let D := manifoldDdc J L L.contMDiff
    ∀ x, let w := δ / (δ + Real.exp (1 - L x))
         (D + manifoldDdc J f f.contMDiff) x = w • D x + (w * (1 - w)) • Q x

/-- The density of the numerator of the fixed intersection in the
reference Riemannian measure, without a factorial rescaling. -/
def wedgeDensity {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A R : Form E G 2) : G → ℝ :=
  formDensity h b (castForm (by omega) (wedge (formWedgePow A d) R))

/-- An integrable majorant on a full-volume open set suffices. No
limit of regularized divisor measures is needed. -/
def VanishingIntersection {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (t : Sc) : Prop :=
  exteriorDerivative A = 0 → (∀ x, 0 ≤ t x) →
  ∀ F : G → ℝ, Integrable F (vol h) →
    (∀ δ : ℝ, 0 < δ → ∀ f : Sc, (∀ x, f x = Real.log (δ + t x)) →
      ∀ᵐ x ∂vol h, 0 < t x ∧
        |wedgeDensity b h A (χ + manifoldDdc J f f.contMDiff) x| ≤ δ / (δ + t x) * F x) →
    traceIntersection (d := d) (b.reindex (finCongr (by omega))) A χ = 0

/-- Use only the smooth volume on the resolution and the local rank
drop in the existing adapted charts. The open set can exclude other
components as well. The degree d + 1 is positive on the divisor. -/
def ExceptionalIntersection {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (t : Sc)
    (Ω : TopologicalSpace.Opens G) (L : C^∞⟮I, Ω; ℝ⟯) : Prop :=
  let H := h.restrictOpen Ω
  let Θ := pullback (Subtype.val : Ω → G) contMDiff_subtype_val A
  IsComplexOriented b → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 A → IsSemipositive11 Θ → (∀ x, 0 ≤ t x) →
  (∀ᵐ x ∂vol h, x ∈ Ω) → (∀ x : Ω, t x.val = Real.exp (1 - L x)) →
  pullback (Subtype.val : Ω → G) contMDiff_subtype_val χ = manifoldDdc J L L.contMDiff →
  ∀ {ι : Type*} [Fintype ι] (V : ι → Set Ω), (∀ x, ∃ i, x ∈ V i) →
    (∀ i, nativeDiscAdaptedPatch L H Θ d (V i)) →
    traceIntersection (d := d + 1) (b.reindex (finCongr (by omega))) A χ = 0

end MMPCheck.Projective
end
