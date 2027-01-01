/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPartialMetricHomothety
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicMetricEvolution
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicDiffeomorphisms

/-! # Finite physical metric homothety on the original surviving chart domains -/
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

/-- The very same partial characteristic diffeomorphism supplied on a regular
comparison chart is a homothety of the actual physical metrics. The closed
smoothness slab is chosen inside the original open window, and the age ratio
is proved positive from that window. No complete spatial flow is assumed. -/
theorem tangent_regular_chart_characteristic_partial_metric_homothety {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    {l s t u : ℝ} (ls : l < s) (st : s ≤ t) (tu : t < u)
    (band : Ioo l u ⊆ interior K.lim.times) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    let I := 𝓡 K.lim.dim
    ∀ (Z : (p : ℝ × V) → TangentSpace (𝓘(ℝ).prod I) p),
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × V))) →
      (∀ p, (Z p).1 = 1) →
      (∀ q ∈ Icc s t, ∀ x, (Z (q,x)).2 = -gradientFun (g q) (F q) x) →
      ∀ (U U' : Opens V) (D : U ≃ₘ⟮I, I⟯ U'),
        (∀ x : U, t - s ∈ maximalIntegralCurveInterval Z (s, x.val)) →
        (∀ x : U, (D x).val = (maximalIntegralCurve Z (s, x.val) (t - s)).2) →
        ∃ hscale : 0 < ((0 - t) / (0 - s)),
          Diffeomorph.pullbackMetricCross ((g t).restrictOpen U') D =
            scaleMetric ((0 - t) / (0 - s)) hscale ((g s).restrictOpen U) := by
  intro A hI v g F I Z smooth clock velocity U U' D survives actual
  let c := (l + s) / 2
  let d := (t + u) / 2
  have lc : l < c := by dsimp only [c]; linarith
  have cs : c < s := by dsimp only [c]; linarith
  have td : t < d := by dsimp only [d]; linarith
  have du : d < u := by dsimp only [d]; linarith
  have inside : Icc c d ⊆ interior K.lim.times := fun q hq =>
    band ⟨lc.trans_le hq.1, hq.2.trans_lt du⟩
  have hg := (K.lim.isRicciFlowOn.restrictOpen V).locallySmooth c
    (interior_subset (inside (left_mem_Icc.mpr (cs.le.trans (st.trans td.le))))) d
    (interior_subset (inside (right_mem_Icc.mpr (cs.le.trans (st.trans td.le)))))
    (cs.le.trans (st.trans td.le))
  have ht : t ∈ interior K.lim.times := band ⟨ls.trans_le st, tu⟩
  have tneg : t < 0 := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have sneg : s < 0 := st.trans_lt tneg
  have localRate (q : ℝ) (hq : q ∈ Ioo s t) :=
    P.tangent_regular_chart_characteristic_metric_evolution hε hgood hW hb htimes σ hσ K V
      (band ⟨ls.trans hq.1, hq.2.trans tu⟩)
  let X (q : ℝ) : Cₛ^∞⟮I; EuclideanSpace ℝ (Fin K.lim.dim), (TangentSpace I : V → Type _)⟯ :=
    if hq : q ∈ Ioo s t then gradG (g q) ⟨F q, (localRate q hq).choose⟩ else 0
  refine ⟨div_pos (sub_pos.mpr tneg) (sub_pos.mpr sneg), ?_⟩
  apply characteristic_partial_diffeomorph_pullback_metric_eq g X hg cs st td tneg
    Z smooth clock ?_ ?_ U U' D survives actual
  · intro q hq y
    rw [velocity q (Ioo_subset_Icc_self hq) y]
    dsimp only [X]
    rw [dite_eq_left hq]
    rfl
  · intro q hq
    dsimp only [X]
    rw [dite_eq_left hq]
    exact (localRate q hq).choose_spec

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
