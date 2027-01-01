/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicField
import RicciFlow.VolumeDichotomy.ClosedTimeBandCharacteristicSuspension
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPartialDiffeomorphism
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatCommutator
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient

/-! # The partial diffeomorphisms of the calibrated potential on the prescribed charts -/
noncomputable section
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Analysis.Calculus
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

/-- On every compact band inside a prescribed comparison chart, the actual negative
calibrated gradient generates a diffeomorphism between its forward and backward
survival domains. Both ends use the same field and the same physical clock. -/
theorem tangent_regular_chart_characteristic_partial_diffeomorphisms
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier)
    (W : ℝ) {l s t u : ℝ} (ls : l < s) (st : s ≤ t) (tu : t < u)
    (band : Ioo l u ⊆ interior K.lim.times) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    let I := 𝓡 K.lim.dim
    ∃ Z : (p : ℝ × V) → TangentSpace (𝓘(ℝ).prod I) p,
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × V))) ∧
      (∀ p, (Z p).1 = 1) ∧
      (∀ q ∈ Icc s t, ∀ x, (Z (q,x)).2 = -gradientFun (g q) (F q) x) ∧
      ∀ c d : ℝ, ∃ (U U' : Opens V) (D : U ≃ₘ⟮I, I⟯ U'),
        (∀ x, x ∈ U ↔ d-c ∈ maximalIntegralCurveInterval Z (c,x)) ∧
        (∀ y, y ∈ U' ↔ c-d ∈ maximalIntegralCurveInterval Z (d,y)) ∧
        (∀ x : U, (D x).val = (maximalIntegralCurve Z (c,x.val) (d-c)).2) ∧
        ∀ y : U', (D.symm y).val = (maximalIntegralCurve Z (d,y.val) (c-d)).2 := by
  intro A hI v g F I
  have field := P.tangent_regular_chart_characteristic_field_smooth hb htimes σ hσ K V W
  obtain ⟨Z,clock,velocity,hZ,_,_⟩ := smooth_characteristic_suspension_on_time_band
    (I := I) (fun q x => -gradientFun (g q) (F q) x) ls st tu
    (field.mono (prod_mono band Subset.rfl))
  exact ⟨Z,hZ,clock,velocity,exists_characteristic_diffeomorphism_on_surviving_domains Z hZ clock⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
