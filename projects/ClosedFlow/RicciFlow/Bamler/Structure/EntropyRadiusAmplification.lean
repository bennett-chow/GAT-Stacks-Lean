/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Large near-Euclidean entropy scales improve the original radius

This proves the last Bamler-I implication used in III, arXiv:2009.03243v2,
`Lem_improve_rrm_10`: actual near-maximal entropy at scales much larger than
the tested radii forces every fixed radius multiplier, including ten.

Production of those entropy scales by the two-coordinate slicing geometry and
`Lem_weak_bckwds_pseudo` is not asserted here. The full-domain smooth Ricci-flow
premise is explicit; a slab restriction cannot silently discard the forward
part of the original curvature radius. The caller's kernel is retained on its
actual entropy row using uniqueness against the constructed canonical kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

/-- The supplied entropy at physical age `R²` controls the FULL original
two-sided radius; the full-domain flow hypothesis is not a slab truncation. -/
theorem exists_original_radius_bound_of_entropy_scale :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : ClosedUnitRicciSource.{u} E,
      RicciFlow.Geometry.Flow.IsRicciFlowOn X.data.S.base.metric X.domain.carrier →
      ∀ R : ℝ, 0 < R → Icc (X.time - R ^ 2) X.time ⊆ X.domain.carrier →
        X.kernelStart ≤ X.time - R ^ 2 →
        -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel
          (X.time - R ^ 2) X.time X.data.basepoint →
        ENNReal.ofReal (ε * R) ≤ X.radius := by
  obtain ⟨ε, hε, hbound⟩ := RicciFlow.Bamler.Regularity.exists_entropy_regularity_scale.{u, uE, uE}
    (I := 𝓘(ℝ, E))
  refine ⟨ε, hε, ?_⟩
  intro X hflow R hR hwindow hstart hN
  let K := intervalHeatKernel X.data.S.base.metric X.interval hflow.metric_local_extension
  have hK := isEvolvingHeatKernelOn_intervalHeatKernel X.data.S.base.metric
    X.interval hflow.metric_local_extension
  have htime : X.time - R ^ 2 < X.time := sub_lt_self _ (sq_pos_of_pos hR)
  have heq (z : X.data.M) : X.kernel X.data.basepoint X.time z (X.time - R ^ 2) =
      K X.data.basepoint X.time z (X.time - R ^ 2) :=
    X.isKernel.eqOn_overlap (hK _ _ htime hwindow)
      (x := ((X.time, X.data.basepoint), (X.time - R ^ 2, z)))
      ⟨max_le hstart le_rfl, htime, le_min le_rfl le_rfl⟩
  have hN' : -ε ≤ pointedNashEntropy X.data.S.base.metric K
      (X.time - R ^ 2) X.time X.data.basepoint := by
    rw [← pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric heq]
    exact hN
  exact hbound X.domain X.data X.interval X.regular hflow K hK X.time R hR
    hwindow X.data.basepoint hN'

/-- On a sequence of actual closed rows, near-maximal entropy at scales
`R_i / r_i → ∞` implies eventual improvement by EVERY fixed positive multiplier.
In particular, choosing `factor = 10` gives the terminal factor-ten implication.
The scales themselves remain a separate geometric production problem. -/
theorem eventually_original_radius_ge_mul_of_entropy_scales
    (X : ℕ → ClosedUnitRicciSource.{u} E) (r R : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (X i).data.S.base.metric (X i).domain.carrier)
    (hwindow : ∀ i, Icc ((X i).time - R i ^ 2) (X i).time ⊆ (X i).domain.carrier)
    (hstart : ∀ i, (X i).kernelStart ≤ (X i).time - R i ^ 2)
    (hnear : ∀ ε > 0, ∀ᶠ i in atTop,
      -ε ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        ((X i).time - R i ^ 2) (X i).time (X i).data.basepoint)
    (hlarge : Tendsto (fun i => R i / r i) atTop atTop) :
    ∀ factor > 0, ∀ᶠ i in atTop, ENNReal.ofReal (factor * r i) ≤ (X i).radius := by
  obtain ⟨ε, hε, hbound⟩ := exists_original_radius_bound_of_entropy_scale (E := E)
  intro factor _
  filter_upwards [hnear ε hε, hlarge.eventually (eventually_ge_atTop (factor / ε))]
    with i hNi hratio
  have hmul : factor * r i ≤ ε * R i := by
    simpa only [mul_comm] using (div_le_div_iff₀ hε (hr i)).mp hratio
  exact (ENNReal.ofReal_le_ofReal hmul).trans
    (hbound (X i) (hflow i) (R i) (hR i) (hwindow i) (hstart i) hNi)

end RicciFlow.Bamler.Structure
