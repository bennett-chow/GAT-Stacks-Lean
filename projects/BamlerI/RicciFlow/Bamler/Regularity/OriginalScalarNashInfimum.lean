/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.OriginalScalarNashThreshold

/-!
# Original-reference entropy infimum with a uniform original scalar bound

This is a conditional version of the nonempty-cylinder assertion in original
Claim 10.7. The same original kernel, source volume and reference zero are
retained on changing original domains. The uniform scalar lower bound at time
zero is an explicit additional hypothesis. No original-source completion or
correction is asserted. The terminal face and theta=1 remain included.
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

/-- With one uniform scalar lower bound at the ORIGINAL reference, the real
infimum of original Nash entropy tends to zero on each nonempty source
open terminal ball times `[θ,1]`, including the terminal singleton. -/
theorem tendsto_sInf_original_nash_on_open_cylinder_of_scalar_lower_bound
    (Rmin : ℝ)
    (D : ℕ → RealTimeInterval)
    (F : ∀ i, PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) (D i))
    (hcompact : ∀ i, CompactSpace (F i).M)
    (hconn : ∀ i, ConnectedSpace (F i).M)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F i).S.base.metric (D i).carrier)
    (hcarrier : ∀ i, Icc (0 : ℝ) 1 ⊆ (D i).carrier)
    (hscalar : ∀ i y, Rmin ≤ metricScalarAt ((F i).S.base.metric 0) y) :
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
    exists_original_nash_threshold_of_scalar_lower_bound.{u, uE}
      (E := E) (max 0 (-Rmin)) e (le_max_left _ _) he heone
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
      hbound (D i) (F i) (hinterval i) (hflow i)
        (F i).basepoint 1 1 zero_lt_one hwindow
        (by
          intro y
          have hh : -(max 0 (-Rmin)) ≤ Rmin := by
            have hm := le_max_right 0 (-Rmin)
            linarith only [hm]
          simpa only [one_pow, sub_self, inv_one, mul_one, g] using hh.trans (hscalar i y))
        hni t htarget x hball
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
