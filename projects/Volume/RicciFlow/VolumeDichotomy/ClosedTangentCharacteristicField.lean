/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketCharacteristics
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatCommutator
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient

/-! # Joint smoothness of the actual time-dependent characteristic field -/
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

/-- The negative gradient of the calibrated potential is jointly smooth on the interior
of the physical comparison chart. Its construction only needs the actual limiting density. -/
theorem tangent_regular_chart_characteristic_field_smooth
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier)
    (W : ℝ) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) (𝓡 K.lim.dim).tangent ∞
      (fun p : ℝ × V => (⟨p.2,-gradientFun (g p.1) (F p.1) p.2⟩ :
        TangentBundle (𝓡 K.lim.dim) V)) (interior K.lim.times ×ˢ univ) := by
  intro A hI v g F
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply ContMDiffAt.contMDiffWithinAt
  obtain ⟨l,r,hin,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  let c := (l+t)/2
  let d := (t+r)/2
  have hlc : l < c := by dsimp only [c]; linarith [hin.1]
  have hdr : d < r := by dsimp only [d]; linarith [hin.2]
  have hinside : Icc c d ⊆ interior K.lim.times := fun q hq =>
    hsub ⟨hlc.trans_le hq.1,hq.2.trans_lt hdr⟩
  have htime : t ∈ Ioo c d := by dsimp only [c,d]; constructor <;> linarith [hin.1,hin.2]
  have hcd : c < d := htime.1.trans htime.2
  let S : SolutionOn (RealTimeInterval.closed c d hcd.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hcd
    ((K.lim.isRicciFlowOn.mono (hinside.trans interior_subset)).restrictOpen V)
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have hk : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => v (z.1,z.2.val)) {z | z.1 ∈ interior K.lim.times} :=
    pos.1.comp (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn (fun _ hz => hz)
  have hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => F z.1 z.2) {z | z.1 ∈ interior K.lim.times} := by
    intro z hz
    have hlog := (Real.contDiffAt_log.mpr (pos.2 (z.1,z.2.val) hz).ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => v (q.1,q.2.val)) (x := z) (hk z hz)
    have neg := ((htimes none).le (K.lim.times_subset (interior_subset hz))).2.trans_le hb
    have hbase := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) (sub_pos.mpr neg)
    have hage : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
        (fun q : ℝ × V => 4*Real.pi*(0-q.1)) {q | q.1 ∈ interior K.lim.times} z :=
      contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
    have hn := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => 4*Real.pi*(0-q.1)) (x := z) hage
    exact (hlog.neg.sub (contMDiffWithinAt_const.mul hn)).sub contMDiffWithinAt_const
  have negative := hS.smoothMetric.gradient_joint_contMDiffOn (f := fun p => -F p.1 p.2)
    (hf.neg.mono (fun p hp => hinside (Ioo_subset_Icc_self hp.1)))
  have near : Ioo c d ×ˢ (univ : Set V) ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htime,mem_univ x⟩
  apply (negative.congr (fun p hp => ?_)).contMDiffAt near
  have sf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (F p.1) :=
    hf.comp_contMDiff (f := fun y : V => (p.1,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => hinside (Ioo_subset_Icc_self hp.1))
  exact congrArg (fun w => (⟨p.2,w⟩ : TangentBundle (𝓡 K.lim.dim) V))
    (gradientFun_neg (g p.1) (sf.mdifferentiableAt (by simp))).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
