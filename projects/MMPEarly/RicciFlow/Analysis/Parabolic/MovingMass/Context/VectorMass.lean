/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Context.CovectorMass
import RicciFlow.Analysis.Parabolic.VectorGalerkin
/-! Actual reverse-clock vector mass and its exact scalar-curvature cancellation. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingHodge
open Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩

/-- Reversed mass uses the evolving vector metric, not the cometric. -/
def reversedVectorMass (S : SolutionOn (I := I) (M := M) D) (Ω : Set M)
    (c τ : ℝ) (v w : VectorField I M) : ℝ :=
  ∫ x in Ω, (S.base.metric (c - τ)).inner x (v x) (w x) ∂μ S (c - τ)
/-- The vector gradient is the actual Levi-Civita derivative. -/
def vectorGradient (g : SmoothRiemannianMetric I M)
    (v w : VectorField I M) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    g.inner x ((LeviCivita g).toFun v x (smoothOrthoFrame g x i x))
      ((LeviCivita g).toFun w x (smoothOrthoFrame g x i x))
/-- Reverse-clock form includes the scalar-volume potential. -/
def reversedVectorForm
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M)
    (c τ : ℝ) (v w : VectorField I M) : ℝ :=
  ∫ x in Ω, vectorGradient (S.base.metric (c - τ)) v w x +
    ricciTensor (S.base.metric (c - τ)) x (v x) (w x) +
    S.scalar (c - τ) x * (S.base.metric (c - τ)).inner x (v x) (w x) ∂μ S (c - τ)
/-- Both signs are positive in the reversed-clock mass derivative. -/
def reversedVectorMassDot
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M)
    (c τ : ℝ) (v w : VectorField I M) : ℝ :=
  ∫ x in Ω, 2 * ricciTensor (S.base.metric (c - τ)) x (v x) (w x) +
    S.scalar (c - τ) x * (S.base.metric (c - τ)).inner x (v x) (w x) ∂μ S (c - τ)
/-- No equation for the coefficient derivative is assumed. -/
def VectorMassContract
    [BoundarylessManifold I M] : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ Ω : Set M, IsOpen Ω → IsCompact (closure Ω) →
  ∀ v w : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    HasCompactSupport (v : VectorField I M) → HasCompactSupport (w : VectorField I M) →
    tsupport (v : VectorField I M) ⊆ Ω → tsupport (w : VectorField I M) ⊆ Ω →
  ∀ c τ, c - τ ∈ D.regular →
    HasDerivAt (fun q => reversedVectorMass S Ω c q v w)
      (reversedVectorMassDot S Ω c τ v w) τ
/-- The reverse equation yields the same negative scalar-curvature energy term. -/
theorem reversed_vector_cancellation
    [BoundarylessManifold I M]
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M) (c τ : ℝ)
    (v : VectorField I M)
    (hG : IntegrableOn (vectorGradient (S.base.metric (c - τ)) v v) Ω (μ S (c - τ)))
    (hQ : IntegrableOn (fun x => ricciTensor (S.base.metric (c - τ)) x (v x) (v x))
      Ω (μ S (c - τ)))
    (hR : IntegrableOn (fun x => S.scalar (c - τ) x *
      (S.base.metric (c - τ)).inner x (v x) (v x)) Ω (μ S (c - τ))) :
    reversedVectorMassDot S Ω c τ v v - 2 * reversedVectorForm S Ω c τ v v =
      -2 * (∫ x in Ω, vectorGradient (S.base.metric (c - τ)) v v x ∂μ S (c - τ)) -
      ∫ x in Ω, S.scalar (c - τ) x *
        (S.base.metric (c - τ)).inner x (v x) (v x) ∂μ S (c - τ) := by
  have hsum := integral_add (hG.add hQ) hR
  simp only [Pi.add_apply] at hsum
  unfold reversedVectorMassDot reversedVectorForm
  rw [integral_add (hQ.const_mul 2) hR, integral_const_mul,
    hsum, integral_add hG hQ]
  ring
end Pro.MovingHodge
