/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.OriginalNashScaling

/-!
# The original-reference infimum in Claim 10.7, in dimension one

This is the literal original reference zero and terminal time one, with the
source OPEN terminal ball and CLOSED time interval. The value set is proved
nonempty and bounded below before its real infimum is used. The nonempty
source window `0 < θ ≤ 1` is explicit; the printed `θ > 1` empty-window
notation remains a separate source question. No higher-dimensional terminal
entropy assertion or full Claim 10.7 completion is inferred.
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

/-- The one-dimensional, nonempty-window version of Bamler I Claim 10.7:
the infimum of the SAME original-reference Nash entropy converges to zero
on each actual open terminal ball times the closed interval `[θ,1]`.
Both time faces, including the terminal-only case `θ=1`, are retained. -/
theorem tendsto_sInf_original_nash_on_open_cylinder_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1)
    (D : ℕ → RealTimeInterval)
    (F : ∀ i, PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) (D i))
    (hcompact : ∀ i, CompactSpace (F i).M)
    (hconn : ∀ i, ConnectedSpace (F i).M)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F i).S.base.metric (D i).carrier)
    (hcarrier : ∀ i, Icc (0 : ℝ) 1 ⊆ (D i).carrier) :
    letI : ∀ i, CompactSpace (F i).M := hcompact
    letI : ∀ i, ConnectedSpace (F i).M := hconn
    let g := fun i t => (F i).S.base.metric t
    let K := fun i => intervalHeatKernel (g i) (hinterval i)
      (hflow i).metric_local_extension
    Tendsto (fun i => pointedNashEntropy (g i) (K i) 0 1 (F i).basepoint)
      atTop (𝓝 0) →
    ∀ A θ : ℝ, 0 < A → 0 < θ → θ ≤ 1 →
      Tendsto (fun i => sInf {z : ℝ | ∃ t ∈ Icc θ 1,
        ∃ x ∈ riemannianBallOf (g i 1) (F i).basepoint A,
          z = pointedNashEntropy (g i) (K i) 0 t x}) atTop (𝓝 0) := by
  let : ∀ i, CompactSpace (F i).M := hcompact
  let : ∀ i, ConnectedSpace (F i).M := hconn
  dsimp only
  intro hN A θ hA hθ hθone
  let g := fun i t => (F i).S.base.metric t
  let K := fun i => intervalHeatKernel (g i) (hinterval i)
    (hflow i).metric_local_extension
  let V (i : ℕ) : Set ℝ := {z | ∃ t ∈ Icc θ 1,
    ∃ x ∈ riemannianBallOf (g i 1) (F i).basepoint A,
      z = pointedNashEntropy (g i) (K i) 0 t x}
  have hbase (i : ℕ) :
      pointedNashEntropy (g i) (K i) 0 1 (F i).basepoint ∈ V i := by
    refine ⟨1, ⟨hθone, le_rfl⟩, (F i).basepoint, ?_, rfl⟩
    simp only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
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
    exists_original_nash_threshold_of_finrank_eq_one.{u, uE} hdim e he heone
  have hinput : ∀ᶠ i in atTop,
      -δ ≤ pointedNashEntropy (g i) (K i) 0 1 (F i).basepoint := by
    filter_upwards [(Metric.tendsto_nhds.mp hN) δ hδ] with i hi
    have hh := (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using hi)).1
    exact hh.le
  filter_upwards [hinput, (Metric.tendsto_nhds.mp hN) (a/2) (by positivity)]
    with i hi hsmall
  have hlower : ∀ z ∈ V i, -e ≤ z := by
    rintro z ⟨t, ht, x, hx, rfl⟩
    have hwindow : Icc ((1 : ℝ)-1^2) 1 ⊆ (D i).carrier := by
      simpa only [one_pow, sub_self] using hcarrier i
    have hni : -δ ≤ pointedNashEntropy (g i) (K i) (1-1^2) 1 (F i).basepoint := by
      simpa only [one_pow, sub_self] using hi
    have htarget : t ∈ Icc (1-(1-e)*1^2) 1 ∩ (D i).carrier := by
      refine ⟨⟨by nlinarith [ht.1], ht.2⟩, hcarrier i ⟨hθ.le.trans ht.1, ht.2⟩⟩
    have hball : x ∈ riemannianClosedBallOf (g i 1) (F i).basepoint (e⁻¹*1) := by
      change riemannianEDistOf (g i 1) (F i).basepoint x ≤ ENNReal.ofReal (e⁻¹*1)
      exact hx.le.trans (ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using hArad))
    simpa only [one_pow, sub_self] using
      hbound (D i) (F i) (hinterval i) (hregular i) (hflow i)
        (F i).basepoint 1 1 zero_lt_one hwindow hni t htarget x hball
  have hne : (V i).Nonempty := ⟨_, hbase i⟩
  have hbdd : BddBelow (V i) := ⟨-e, hlower⟩
  have hlow : -e ≤ sInf (V i) := le_csInf hne hlower
  have hupp := csInf_le hbdd (hbase i)
  have hsmall' : |pointedNashEntropy (g i) (K i) 0 1 (F i).basepoint| < a/2 := by
    simpa only [Real.dist_eq, sub_zero] using hsmall
  change dist (sInf (V i)) 0 < a
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · linarith
  · linarith [(abs_lt.mp hsmall').2]

end RicciFlow.Bamler.Regularity
