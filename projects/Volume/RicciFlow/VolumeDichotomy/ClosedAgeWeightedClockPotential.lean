/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGrowth
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedPotentialTransport

/-! # Derivative of the age-weighted potential on physical clock lines -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On an ordinary chart worldline the derivative of age times the calibrated
distinguished potential equals minus age times the scalar curvature. -/
theorem age_weighted_potential_clock_derivative {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0-r))
    HasDerivAt (fun r => (0-r) * (f r x-W)) (-(0-t)*metricScalarAt g x) t ∧
      -(0-t)*metricScalarAt g x ≤ 0 := by
  intro A hI v g f
  have norm := P.tangent_regular_chart_source_entropy_normalization
    hε hgood hW hb htimes σ hσ K V ht x
  change (0-t)*(metricScalarAt g x + normGradSqFun g (f t) x) = f t x-W at norm
  have time := P.tangent_regular_chart_distinguished_potential_hasDerivAt
    hε hgood hb htimes σ hσ K V ht x
  change HasDerivAt (fun r => f r x) (normGradSqFun g (f t) x) t at time
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have age : HasDerivAt (fun r : ℝ => 0-r) (0-1) t :=
    (hasDerivAt_const t (0 : ℝ)).sub (hasDerivAt_id t)
  refine ⟨(age.mul (time.sub_const W)).congr_deriv ?_,?_⟩
  · linarith only [norm]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr neg.le))
      (P.tangent_regular_chart_scalar_nonnegative hε hgood hb htimes σ hσ K V ht x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
