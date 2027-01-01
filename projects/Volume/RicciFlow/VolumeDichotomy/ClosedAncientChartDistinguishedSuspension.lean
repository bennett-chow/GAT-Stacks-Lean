/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartCharacteristicMetricHomothety
import RicciFlow.VolumeDichotomy.ClosedAncientChartSmoothPositiveDensity
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicDiffeomorphisms

/-! # The local characteristic and its physical metric scale on the original comparison -/
noncomputable section
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.PDE.RicciFlow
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

/-- A single smooth suspension realizes the negative gradient of the actual
distinguished potential throughout the physical band on this comparison chart. -/
theorem ancient_chart_distinguished_characteristic_suspension (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (W : ℝ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier)
    {l s t u : ℝ} (ls : l < s) (st : s ≤ t) (tu : t < u)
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
      ∀ q ∈ Icc s t, ∀ x, (Z (q,x)).2 = -gradientFun (g q) (F q) x := by
  intro A hI v g F I
  let c := (l+s)/2
  let d := (t+u)/2
  have lc : l < c := by dsimp only [c]; linarith
  have cs : c < s := by dsimp only [c]; linarith
  have td : t < d := by dsimp only [d]; linarith
  have du : d < u := by dsimp only [d]; linarith
  have inside : Icc c d ⊆ interior K.lim.times := fun q hq =>
    band ⟨lc.trans_le hq.1,hq.2.trans_lt du⟩
  have cd := cs.trans (st.trans_lt td)
  let S : SolutionOn (RealTimeInterval.closed c d cd.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn cd
    ((K.lim.isRicciFlowOn.mono (inside.trans interior_subset)).restrictOpen V)
  have pos := (P.original_ancient_chart_smooth_positive_density full conc σ hσ K).1
  have hk : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => v (z.1,z.2.val)) {z | z.1 ∈ interior K.lim.times} :=
    pos.1.comp (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn (fun _ hz => hz)
  have hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => F z.1 z.2) {z | z.1 ∈ interior K.lim.times} := by
    intro z hz
    have hlog := (Real.contDiffAt_log.mpr (pos.2 (z.1,z.2.val) hz).ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => v (q.1,q.2.val)) (x := z) (hk z hz)
    have neg := (K.lim.times_subset (interior_subset hz)).1
    have hbase := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) (sub_pos.mpr neg)
    have hage : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
        (fun q : ℝ × V => 4*Real.pi*(0-q.1)) {q | q.1 ∈ interior K.lim.times} z :=
      contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
    have hn := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => 4*Real.pi*(0-q.1)) (x := z) hage
    exact (hlog.neg.sub (contMDiffWithinAt_const.mul hn)).sub contMDiffWithinAt_const
  have negative := hS.smoothMetric.gradient_joint_contMDiffOn (f := fun p => -F p.1 p.2)
    (hf.neg.mono (fun p hp => inside (Ioo_subset_Icc_self hp.1)))
  have field : ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × V => (⟨p.2,-gradientFun (g p.1) (F p.1) p.2⟩ : TangentBundle I V))
      (Ioo c d ×ˢ univ) := by
    apply negative.congr
    intro p hp
    have sf : ContMDiff I 𝓘(ℝ) ∞ (F p.1) :=
      hf.comp_contMDiff (f := fun y : V => (p.1,y)) (contMDiff_const.prodMk contMDiff_id)
        (fun _ => inside (Ioo_subset_Icc_self hp.1))
    exact congrArg (fun w => (⟨p.2,w⟩ : TangentBundle I V))
      (gradientFun_neg (g p.1) (sf.mdifferentiableAt (by simp))).symm
  obtain ⟨Z,clock,velocity,smooth,_,_⟩ := smooth_characteristic_suspension_on_time_band
    (I := I) (fun q x => -gradientFun (g q) (F q) x) cs st td field
  exact ⟨Z,smooth,clock,velocity⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
