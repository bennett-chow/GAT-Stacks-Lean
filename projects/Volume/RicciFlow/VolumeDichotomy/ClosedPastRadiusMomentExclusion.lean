/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedStrongStratum
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Arbitrary-pole radius exclusion from the two genuine geometric alternatives -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : RealTimeInterval}

/-- A true radius upper bound at one point excludes both geometric
alternatives at every strictly larger intermediate scale. The flow, kernel,
pole, time and upper scale are unchanged. No covering conclusion is assumed. -/
theorem closedPast_mem_strong_stratum_of_curvatureRadius_le
    (S : SolutionOn (I := I) (M := M) D) (K : KernelFunction M) (k : ℕ)
    {η c ℓ t : ℝ} {L : ℝ≥0∞} (p : M) (ht : t ∈ D.carrier)
    (hc : 0 < c) (hℓ : 0 ≤ ℓ)
    (hrad : curvatureRadius S p t ≤ ENNReal.ofReal (c * ℓ))
    (hregularity : ∀ u : ℝ, ℓ < u → ENNReal.ofReal u < L →
      ((IsAlmostSelfsimilar S K t η u p ∧
          IsStronglySplit S.base.metric K t η u p ((k : ℤ) + 1)) ∨
        (IsAlmostSelfsimilar S K t η u p ∧ IsScaleNormalizedAlmostStatic S K t η u p ∧
          IsStronglySplit S.base.metric K t η u p ((k : ℤ) - 1))) →
        ENNReal.ofReal (c * u) ≤ curvatureRadius S p t) :
    (p,t) ∈ scaleNormalizedStrongQuantitativeStratum S K η k ℓ L := by
  refine ⟨ht,?_⟩
  intro u hu hupper
  have hu0 : 0 < u := hℓ.trans_lt hu
  have hlt : ENNReal.ofReal (c * ℓ) < ENNReal.ofReal (c * u) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hu0)).2 (mul_lt_mul_of_pos_left hu hc)
  constructor
  · intro hbad
    exact (not_lt_of_ge ((hregularity u hu hupper (Or.inl hbad)).trans hrad)) hlt
  · intro hbad
    exact (not_lt_of_ge ((hregularity u hu hupper (Or.inr hbad)).trans hrad)) hlt

end RicciFlow.VolumeDichotomy
