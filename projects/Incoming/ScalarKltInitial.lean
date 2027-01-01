/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarReturn
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltinitial

/-! # The live initial predicate in the original gauge

The function φ in this theorem is in the affine gauge. Thus the
potential supplied to the geometric consumer is φ(t) + A + t B.
-/

open Filter Set MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck

variable {M F V : Type*} [MeasurableSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Take q to be the Riemannian metric of the initial ambient Kähler form. -/
theorem scalar_klt_initial (q : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    {σ : Measure M} {p : M → V} {φ : ℝ → V → ℝ} {u A B : V → ℝ}
    {b T d D c Du DA : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    (hp : MeasurableEmbedding p) (hμ : riemannianVolumeMeasure 𝓘(ℝ, F) V q ≪ σ.map p)
    (hc : ∀ y, ConcaveOn ℝ (Ioo 0 T) (fun t => φ t (p y) - d * t * Real.log t))
    (hs : ∀ y, |φ b (p y)| ≤ D ∧ |φ (2 * b) (p y)| ≤ D)
    (ht : ∀ᵐ y ∂σ, Tendsto (fun t => φ t (p y)) (𝓝[>] 0) (𝓝 (u (p y) + c)))
    (hφ : ∀ t ∈ Ioo 0 T, Continuous (φ t))
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du)
    (hA : Continuous A) (hA' : ∀ x, |A x| ≤ DA) (hB : Continuous B) :
    nativeDiscPointKltInitial F (fun t x => φ t x + A x + t * B x)
      (fun x => u x + c + A x) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, F) V q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  obtain ⟨husc, hbnd, hlim⟩ :=
    scalar_return_to_regular hb hT hp hμ hc hs ht hφ hu hu' hA hA' hB
  exact ⟨husc, hbnd, q, hlim⟩

end MMPCheck
