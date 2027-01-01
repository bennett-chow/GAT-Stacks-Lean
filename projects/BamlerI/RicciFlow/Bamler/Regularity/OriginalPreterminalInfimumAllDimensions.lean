/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.OriginalPreterminalInfimum
import RicciFlow.Bamler.Regularity.OriginalScalarNashThreshold

/-!
# The original buffered entropy infimum in every positive dimension

The one-dimensional original scalar bound is produced by geometry. Its
terminal entropy threshold supplies a lower bound on each buffered value set;
nonemptiness and the actual entropy sign justify the real infimum. Joining
this with the higher-dimensional result keeps the same original kernel,
source volume, open terminal ball and closed strictly-preterminal window.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- Dimension one supplies the original scalar bound and hence the real
entropy infimum limit on every nonempty buffered original cylinder. The same
full original kernel is chosen before all open balls and closed windows. -/
theorem tendsto_sInf_original_nash_on_original_preterminal_cylinder_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1)
    (D : ℕ → RealTimeInterval)
    (F : ∀ j, PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) (D j))
    (hcompact : ∀ j, CompactSpace (F j).M)
    (hconn : ∀ j, ConnectedSpace (F j).M)
    (hinterval : ∀ j, OrdConnected (D j).carrier)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F j).S.base.metric (D j).carrier)
    (hcarrier : ∀ j, Icc (0 : ℝ) 1 ⊆ (D j).carrier) :
    letI : ∀ j, CompactSpace (F j).M := hcompact
    letI : ∀ j, ConnectedSpace (F j).M := hconn
    let g := fun j s => (F j).S.base.metric s
    let K := fun j => intervalHeatKernel (g j) (hinterval j)
      (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) 0 1
      (F j).basepoint) atTop (𝓝 0) →
    ∀ A θ b : ℝ, 0 < A → 0 < θ → θ ≤ b → b < 1 →
      Tendsto (fun j => sInf {z : ℝ | ∃ t ∈ Icc θ b,
        ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
          z = pointedNashEntropy (g j) (K j) 0 t x}) atTop (𝓝 0) := by
  let : ∀ j, CompactSpace (F j).M := hcompact
  let : ∀ j, ConnectedSpace (F j).M := hconn
  dsimp only
  intro hN A θ b hA hθ hθb hb
  let g := fun j s => (F j).S.base.metric s
  let K := fun j => intervalHeatKernel (g j) (hinterval j)
    (hflow j).metric_local_extension
  let V (j : ℕ) : Set ℝ := {z | ∃ t ∈ Icc θ b,
    ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
      z = pointedNashEntropy (g j) (K j) 0 t x}
  have hbase (j : ℕ) :
      pointedNashEntropy (g j) (K j) 0 θ (F j).basepoint ∈ V j := by
    refine ⟨θ, ⟨le_rfl, hθb⟩, (F j).basepoint, ?_, rfl⟩
    simp only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
  have hnonpos (j : ℕ) :
      pointedNashEntropy (g j) (K j) 0 θ (F j).basepoint ≤ 0 := by
    have hK := isEvolvingHeatKernelOn_intervalHeatKernel (g j) (hinterval j)
      (hflow j).metric_local_extension
    have hwindow : Icc (0 : ℝ) θ ⊆ (D j).carrier := by
      intro t ht
      exact hcarrier j ⟨ht.1, ht.2.trans (hθb.trans hb.le)⟩
    have hh := homogeneousNashEvolution_mem_Icc_on (hflow j) hK
      (show (0 : ℝ) < θ / 2 by linarith)
      (show θ / 2 < θ by linarith) hwindow (F j).basepoint
    exact neg_nonneg.mp (hh.1.trans hh.2)
  apply Metric.tendsto_nhds.mpr
  intro a ha
  let e := min (a/2) (min θ (min 1 (1/(A+1))))
  have he : 0 < e := by dsimp only [e]; positivity
  have hea : e ≤ a/2 := min_le_left _ _
  have heθ : e ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have heone : e ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have herad : e ≤ 1/(A+1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hArad : A ≤ e⁻¹ := by
    have hh : A+1 ≤ e⁻¹ := by
      simpa only [one_div, inv_inv] using inv_anti₀ he herad
    linarith
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_original_nash_threshold_of_scalar_lower_bound.{u, uE}
      (E := E) 0 e le_rfl he heone
  have hinput : ∀ᶠ j in atTop,
      -δ ≤ pointedNashEntropy (g j) (K j) 0 1 (F j).basepoint := by
    filter_upwards [(Metric.tendsto_nhds.mp hN) δ hδ] with j hj
    exact (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using hj)).1.le
  filter_upwards [hinput] with j hj
  have hlower : ∀ z ∈ V j, -e ≤ z := by
    rintro z ⟨t, ht, x, hx, rfl⟩
    have hwindow : Icc ((1 : ℝ)-1^2) 1 ⊆ (D j).carrier := by
      simpa only [one_pow, sub_self] using hcarrier j
    have hni : -δ ≤ pointedNashEntropy (g j) (K j) (1-1^2) 1 (F j).basepoint := by
      simpa only [one_pow, sub_self] using hj
    have htarget : t ∈ Icc (1-(1-e)*1^2) 1 ∩ (D j).carrier := by
      refine ⟨⟨by nlinarith [ht.1], ht.2.trans hb.le⟩,
        hcarrier j ⟨hθ.le.trans ht.1, ht.2.trans hb.le⟩⟩
    have hball : x ∈ riemannianClosedBallOf (g j 1) (F j).basepoint (e⁻¹*1) := by
      change riemannianEDistOf (g j 1) (F j).basepoint x ≤ ENNReal.ofReal (e⁻¹*1)
      exact hx.le.trans (ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using hArad))
    simpa only [one_pow, sub_self] using
      hbound (D j) (F j) (hinterval j) (hflow j)
        (F j).basepoint 1 1 zero_lt_one hwindow
        (by
          intro y
          have hz := metricScalarAt_eq_zero_of_finrank_le_one (g j 0) hdim.le y
          simpa only [one_pow, sub_self, neg_zero, zero_mul, g] using hz.ge)
        hni t htarget x hball
  have hne : (V j).Nonempty := ⟨_, hbase j⟩
  have hbdd : BddBelow (V j) := ⟨-e, hlower⟩
  have hlow : -e ≤ sInf (V j) := le_csInf hne hlower
  have hupp : sInf (V j) ≤ 0 := (csInf_le hbdd (hbase j)).trans (hnonpos j)
  change dist (sInf (V j)) 0 < a
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- The original buffered real-infimum assertion in every positive finite
model dimension. Domains and manifolds may vary, while each target retains
its full original kernel, original reference zero and original volume. -/
theorem tendsto_sInf_original_nash_on_original_preterminal_cylinder_of_pos_finrank
    (D : ℕ → RealTimeInterval)
    (F : ∀ j, PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) (D j))
    (hcompact : ∀ j, CompactSpace (F j).M)
    (hconn : ∀ j, ConnectedSpace (F j).M)
    (hinterval : ∀ j, OrdConnected (D j).carrier)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F j).S.base.metric (D j).carrier)
    (hcarrier : ∀ j, Icc (0 : ℝ) 1 ⊆ (D j).carrier) :
    letI : ∀ j, CompactSpace (F j).M := hcompact
    letI : ∀ j, ConnectedSpace (F j).M := hconn
    let g := fun j s => (F j).S.base.metric s
    let K := fun j => intervalHeatKernel (g j) (hinterval j)
      (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) 0 1
      (F j).basepoint) atTop (𝓝 0) →
    ∀ A θ b : ℝ, 0 < A → 0 < θ → θ ≤ b → b < 1 →
      Tendsto (fun j => sInf {z : ℝ | ∃ t ∈ Icc θ b,
        ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
          z = pointedNashEntropy (g j) (K j) 0 t x}) atTop (𝓝 0) := by
  by_cases hdim : Module.finrank ℝ E = 1
  · exact tendsto_sInf_original_nash_on_original_preterminal_cylinder_of_finrank_eq_one
      hdim D F hcompact hconn hinterval hflow hcarrier
  · have hn : 2 ≤ Module.finrank ℝ E := by
      have hpos := NeZero.ne (Module.finrank ℝ E)
      omega
    exact tendsto_sInf_original_nash_on_original_preterminal_cylinder
      hn D F hcompact hconn hinterval hflow hcarrier

end RicciFlow.Bamler.Regularity
