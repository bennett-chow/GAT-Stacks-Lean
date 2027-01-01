/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicPartialDensity
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicMetricHomothety
import RicciFlow.VolumeDichotomy.ClosedDistinguishedMassOnRegularChartHomotheties
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension

/-! # Partial transport for the actual distinguished measure of the chosen soliton limit -/
noncomputable section
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Integral.Measure
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : BorelSpace U := ⟨rfl⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1000000 in
-- The two comaps use dependent slice embeddings of the same finite time map.
/-- Forward and backward transport of the genuine distinguished measure on each
surviving chart domain are exactly its restrictions to the respective images. -/
theorem tangent_distinguished_measure_on_surviving_characteristic_map {ε : ℕ → ℝ}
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
        ∀ (hs : s ∈ K.lim.times) (ht : t ∈ K.lim.times),
          let e (y : U) := K.lim.slice ⟨s,hs⟩ y.val.val
          let j (y : U') := K.lim.slice ⟨t,ht⟩ y.val.val
          let μ : Measure (A.flow.Slice ⟨s,K.lim.times_subset hs⟩) :=
            (A.conjugate.probability ⟨s,K.lim.times_subset hs⟩ : Measure _)
          let ν : Measure (A.flow.Slice ⟨t,K.lim.times_subset ht⟩) :=
            (A.conjugate.probability ⟨t,K.lim.times_subset ht⟩ : Measure _)
          (μ.comap e).map D = ν.comap j ∧ (μ.comap e).map (j ∘ D) = ν.restrict (range j) ∧
            (ν.comap j).map (e ∘ D.symm) = μ.restrict (range e) := by
  intro A hI v g F I Z smooth clock velocity U U' D survives actual hs ht e j μ ν
  obtain ⟨pos,metric⟩ := P.tangent_regular_chart_characteristic_partial_metric_homothety hε hgood
    hW hb htimes σ hσ K V ls st tu band Z smooth clock velocity U U' D survives actual
  let c := Real.sqrt ((0-t)/(0-s))
  have cpos : 0 < c := Real.sqrt_pos.mpr pos
  have sq : c^2 = (0-t)/(0-s) := Real.sq_sqrt pos.le
  have ss := band (show s ∈ Ioo l u from ⟨ls,st.trans_lt tu⟩)
  have tt := band (show t ∈ Ioo l u from ⟨ls.trans_le st,tu⟩)
  have sp := ((htimes none).le (K.lim.times_subset hs)).2.trans_le hb
  have age : 0-t = c^2 * (0-s) := (div_eq_iff (sub_pos.mpr sp).ne').mp sq.symm
  let B := RegularChart.restrictOpen K.lim V K.lim.times Subset.rfl K.lim.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  have src : s ∈ B.openTimes := ⟨hs,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ss)⟩
  have dst : t ∈ B.openTimes := ⟨ht,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp tt)⟩
  let UC : Opens B.Carrier := U
  let VC : Opens B.Carrier := U'
  let : SigmaCompactSpace UC := RegularChart.sigmaCompactSpace_opens B UC
  let : SigmaCompactSpace VC := RegularChart.sigmaCompactSpace_opens B VC
  have nogreat (r : ℝ) : ¬ IsGreatest A.times r := by
    intro hr
    obtain ⟨z,rz,zb⟩ := exists_between ((htimes none).le hr.1).2
    exact rz.not_ge (hr.2 ((htimes none).ge ⟨((htimes none).le hr.1).1.trans rz,zb⟩))
  have past (r : ℝ) (hr : r ∈ A.times) : ∃ q ∈ A.times, q < r := by
    obtain ⟨q,aq,qr⟩ := exists_between ((htimes none).le hr).1
    exact ⟨q,(htimes none).ge ⟨aq,qr.trans ((htimes none).le hr).2⟩,qr⟩
  apply closedRegularChart_distinguished_partial_transport A.conjugate _
    (isChartDensity_nonterminalDensity hI A.conjugate nogreat) B hI past src dst UC VC D cpos
  · exact metric.trans (by congr 1; exact sq.symm)
  · intro y
    have dim := P.original_window_convergence_chart_dimension htimes σ hσ K hs sp y.val.val
    have w := P.tangent_regular_chart_partial_characteristic_density hε hgood hb htimes σ hσ K V
      W ls st tu band Z smooth clock velocity U U' D survives actual y c cpos age
    simp only [SmoothConvergence.pullFun, dite_eq_left hs, dite_eq_left ht, id_eq] at w
    change _ = c^K.lim.dim * _
    rw [dim]
    exact w

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
