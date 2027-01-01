/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEquation
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedScalarIdentities

/-! # Calibrating the distinguished potential by its actual source Nash limit

The scalar trace and the differential bracket with the same source entropy
constant give the normalized shrinking identity. The dimension is transported
by the prescribed original chart; no arbitrary spatial integration constant
is substituted for the actual entropy limit.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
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

/-- The additive normalization is precisely the selected original unit Nash
limit. The potential `f-W` satisfies the normalized scalar shrinking identity
on every chart point and every admitted negative chart time. -/
theorem tangent_regular_chart_source_entropy_normalization {ε : ℕ → ℝ}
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
    let f (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    (0-t) * (metricScalarAt g x + normGradSqFun g f x) = f x - W := by
  intro A hI v g f
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have dim := P.original_window_convergence_chart_dimension htimes σ hσ K
    (interior_subset ht) neg x.val
  have tr := P.tangent_regular_chart_scalar_trace hε hgood hb htimes σ hσ K V ht x
  change metricScalarAt g x + laplacian (LeviCivita g) g f x =
    (Module.finrank ℝ E : ℝ) / (2*(0-t)) at tr
  have tr' := (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    (sub_pos.mpr neg).ne')).mp tr
  have br := P.tangent_regular_chart_scalar_selfsimilarity hε hgood hW hb htimes σ hσ K V ht x
  change perelmanDifferentialBracket g (0-t) f x = W at br
  simp only [perelmanDifferentialBracket, finrank_euclideanSpace_fin, dim] at br
  linear_combination tr' - br

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
