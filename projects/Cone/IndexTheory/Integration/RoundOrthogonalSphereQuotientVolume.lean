import IndexTheory.Geometry.RoundOrthogonalSphereQuotient
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering

/-!
# Volume under the actual finite free orthogonal quotient

The round quotient metric, covering and degree are all produced from the same
representation. The volume identity concerns that same quotient projection.
-/

namespace IndexTheory

open Metric Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

noncomputable section

variable {Γ E : Type*} [Group Γ] [Finite Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- Pushing round sphere volume through the actual quotient projection multiplies
its descended metric volume by the order of the acting group. The total quotient
volume is correspondingly the round sphere volume divided by that order. -/
theorem exists_roundVolume_orthogonalSphereQuotient
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    (hfree : ∀ a : Γ, ∀ x : sphere (0 : E) 1, ρ a (x : E) = x → a = 1) :
    letI := orthogonalSphereAction ρ
    letI : ContinuousConstSMul Γ (sphere (0 : E) 1) := {
      continuous_const_smul := fun a => (sphereMap_contMDiff (n := n) (ρ a)).continuous }
    letI : MeasurableSpace (sphere (0 : E) 1) := borel (sphere (0 : E) 1)
    letI : MeasurableSpace (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) :=
      borel (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1))
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin n))
        (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
      letI := c
      ∃ hm : IsManifold (𝓡 n) ∞ (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
        letI := hm
        ∃ hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
            (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))),
          ∃ g : SmoothRiemannianMetric (𝓡 n)
              (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
            localPullMetric g (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) hp =
                roundMetric (E := E) (n := n) ∧
            Measure.map (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)))
                (riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : E) 1)
                  (roundMetric (E := E) (n := n))) =
              (Nat.card Γ : ENNReal) • riemannianVolumeMeasure (I := 𝓡 n)
                (M := MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) g ∧
            riemannianVolumeMeasure (I := 𝓡 n)
                (M := MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) g univ =
              riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : E) 1)
                  (roundMetric (E := E) (n := n)) univ / (Nat.card Γ : ENNReal) := by
  let := orthogonalSphereAction ρ
  let : MeasurableSpace (sphere (0 : E) 1) := borel (sphere (0 : E) 1)
  let : MeasurableSpace (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) :=
    borel (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1))
  let : ContinuousConstSMul Γ (sphere (0 : E) 1) := {
    continuous_const_smul := fun a => (sphereMap_contMDiff (n := n) (ρ a)).continuous }
  obtain ⟨c, hm, hp, ⟨g, hpull, _⟩, _, hcard⟩ :=
    exists_roundMetric_orthogonalSphereQuotient (n := n) ρ hfree
  let := c
  let := hm
  have hvol := riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (roundMetric (E := E) (n := n)) g hp hpull (Nat.card Γ) hcard
  refine ⟨c, hm, hp, g, hpull, hvol, ?_⟩
  let : BorelSpace (sphere (0 : E) 1) := ⟨rfl⟩
  let : BorelSpace (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) := ⟨rfl⟩
  have htotal := congrArg
    (fun μ : Measure (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) => μ univ) hvol
  apply (ENNReal.eq_div_iff
    (by exact_mod_cast (Nat.card_pos : 0 < Nat.card Γ).ne') (by simp)).2
  simpa only [Measure.map_apply hp.contMDiff.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.smul_apply, smul_eq_mul] using htotal.symm

end
end IndexTheory
