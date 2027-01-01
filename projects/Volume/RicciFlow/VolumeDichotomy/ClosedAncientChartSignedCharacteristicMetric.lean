/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicSignedMetricScaling
import RicciFlow.VolumeDichotomy.ClosedAncientChartDistinguishedSuspension
import RicciFlow.VolumeDichotomy.ClosedAncientChartCharacteristicMetricEvolution

/-! # One actual local characteristic with metric scaling on either side of every chart time -/
noncomputable section
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry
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

/-- One smooth realization of the actual ancient chart velocity works for every pair
of times in the band. Its spatial endpoint differential scales the metric by the
ratio of the actual ages, with either ordering of the two times. -/
theorem ancient_chart_exists_characteristic_with_signed_metric_scaling (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    {l a b u : ℝ} (la : l < a) (ab : a ≤ b) (bu : b < u)
    (band : Ioo l u ⊆ interior K.lim.times) :
    let A := P.originalOpenPairs none
    let hI := (P.original_strict_past_setting full conc).ordConnected_times none
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    let I := 𝓡 K.lim.dim
    ∃ Z : (p : ℝ × V) → TangentSpace (𝓘(ℝ).prod I) p,
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × V))) ∧
      (∀ p, (Z p).1 = 1) ∧
      (∀ q ∈ Icc a b, ∀ x, (Z (q,x)).2 = -gradientFun (g q) (F q) x) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ (x : V) (v w : TangentSpace I x),
        t-s ∈ maximalIntegralCurveInterval Z (s,x) →
        let Φ (y : V) := (maximalIntegralCurve Z (s,y) (t-s)).2
        (g t).inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
          ((0-t)/(0-s)) * (g s).inner x v w := by
  intro A ord k g F I
  obtain ⟨Z,sm,clock,velocity⟩ :=
    P.ancient_chart_distinguished_characteristic_suspension full conc W σ hσ K V la ab bu band
  refine ⟨Z,sm,clock,velocity,?_⟩
  intro s hs t ht x v w survives Φ
  let c := (l+a)/2
  let d := (b+u)/2
  have lc : l < c := by dsimp only [c]; linarith
  have ca : c < a := by dsimp only [c]; linarith
  have bd : b < d := by dsimp only [d]; linarith
  have du : d < u := by dsimp only [d]; linarith
  have inside : Icc c d ⊆ interior K.lim.times := fun q hq =>
    band ⟨lc.trans_le hq.1,hq.2.trans_lt du⟩
  have cd := ca.le.trans (ab.trans bd.le)
  have hg := (K.lim.isRicciFlowOn.restrictOpen V).locallySmooth c
    (interior_subset (inside (left_mem_Icc.mpr cd))) d
    (interior_subset (inside (right_mem_Icc.mpr cd))) cd
  have neg := (K.lim.times_subset (interior_subset (band ⟨la.trans_le ab,bu⟩))).1
  have rate (q : ℝ) (hq : q ∈ Ioo (min s t) (max s t)) :=
    P.ancient_chart_characteristic_metric_evolution full conc hε hgood W σ hσ K V
      (band ⟨(la.trans_le (le_min hs.1 ht.1)).trans hq.1,
        hq.2.trans ((max_le hs.2 ht.2).trans_lt bu)⟩)
  let X (q : ℝ) : Cₛ^∞⟮I; EuclideanSpace ℝ (Fin K.lim.dim), (TangentSpace I : V → Type _)⟯ :=
    if hq : q ∈ Ioo (min s t) (max s t) then gradG (g q) ⟨F q,(rate q hq).choose⟩ else 0
  apply characteristic_maximal_signed_pullback_metric_eq g X hg
    ⟨ca.trans_le hs.1,hs.2.trans_lt bd⟩ ⟨ca.trans_le ht.1,ht.2.trans_lt bd⟩
    ((max_le hs.2 ht.2).trans_lt neg) Z sm clock ?_ ?_ x v w survives
  · intro q hq y
    rw [velocity q ⟨(le_min hs.1 ht.1).trans hq.1.le,hq.2.le.trans (max_le hs.2 ht.2)⟩ y]
    dsimp only [X]
    rw [dite_eq_left hq]
    rfl
  · intro q hq
    dsimp only [X]
    rw [dite_eq_left hq]
    exact (rate q hq).choose_spec

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
