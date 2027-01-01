/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass
import RicciFlow.VolumeDichotomy.ClosedDistinguishedMeasureAcrossOverlappingLocalFlows

/-! # Restricted measure transport by the actual maximal characteristic -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M]

/-- The actual time-r map sends the source measure on its maximal surviving domain to
the target measure restricted to its matched chart images. Only surviving source
points of positive measure need to be covered. The reverse time map gives injectivity
on overlaps even when the whole regular spacetime is incomplete. -/
theorem maximal_characteristic_restricted_transport_of_chart_laws
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (μ ν : Measure M) (r : ℝ) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (e j : (i : ℕ) → U i → M)
    (me : ∀ i, MeasurableEmbedding (e i)) (mj : ∀ i, MeasurableEmbedding (j i))
    (survive : ∀ i x, r ∈ maximalIntegralCurveInterval Z (e i x))
    (cover : ∀ᵐ x ∂μ, r ∈ maximalIntegralCurveInterval Z x → x ∈ ⋃ i, range (e i))
    (endpoint : ∀ i x, maximalIntegralCurve Z (e i x) r = j i x)
    (law : ∀ i, (μ.comap (e i)).map (j i) = ν.restrict (range (j i))) :
    (μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x}).map
      (fun x => maximalIntegralCurve Z x r) = ν.restrict (⋃ i, range (j i)) := by
  cases isEmpty_or_nonempty M with
  | inl empty => exact Subsingleton.elim _ _
  | inr inhabited =>
    let Φ (x : M) := maximalIntegralCurve Z x r
    have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    have back {x : M} (ok : r ∈ maximalIntegralCurveInterval Z x) :
        maximalIntegralCurve Z (Φ x) (-r) = x := by
      have zero := zero_mem_maximalIntegralCurveInterval (h1 x)
      have admissible : r + -r ∈ maximalIntegralCurveInterval Z x := by simpa using zero
      rw [← TauCeti.maximalIntegralCurve_add h1 ok admissible, add_neg_cancel,
        maximalIntegralCurve_zero zero]
    have matching (i k : ℕ) (x : U i) (y : U k) : e i x = e k y ↔ j i x = j k y := by
      rw [← endpoint, ← endpoint]
      constructor
      · exact congrArg Φ
      · intro eq
        exact (back (survive i x)).symm.trans
          ((congrArg (fun z => maximalIntegralCurve Z z (-r)) eq).trans (back (survive k y)))
    have domains : {x | r ∈ maximalIntegralCurveInterval Z x} =ᵐ[μ] ⋃ i, range (e i) := by
      filter_upwards [cover] with x hx
      apply propext
      refine ⟨hx, ?_⟩
      intro h
      obtain ⟨i, y, rfl⟩ := mem_iUnion.mp h
      exact survive i y
    obtain ⟨f, _, agrees, transport⟩ := closedDistinguishedTransport_on_union_of_local_flows μ ν
      (Classical.choice inhabited) e j me mj matching law
    rw [Measure.restrict_congr_set domains]
    refine (Measure.map_congr ?_).trans transport
    apply (ae_restrict_iff' (MeasurableSet.iUnion fun i => (me i).measurableSet_range)).mpr
    filter_upwards [] with x hx
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp hx
    exact (endpoint i y).trans (agrees i y).symm

end RicciFlow.VolumeDichotomy
