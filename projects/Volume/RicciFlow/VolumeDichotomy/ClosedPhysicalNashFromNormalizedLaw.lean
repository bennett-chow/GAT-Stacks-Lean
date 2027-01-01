/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatLawFromSurvivingChartFamilies
import RicciFlow.VolumeDichotomy.ClosedIntrinsicNashAtZeroAge
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensityLaw

/-! # Recovering the frozen physical Nash entropy from the dimensionless density law -/
noncomputable section
open Set Function Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
private local instance {M : Type*} [TopologicalSpace M] (U : TopologicalSpace.Opens M) :
    MeasurableSpace U := borel U

/-- The actual transition measure assigns zero mass to the zero set of its
density within any open part of a regular chart. -/
theorem closedRegularChart_ordinary_kernel_pos_ae {I : Set ℝ} {F : MetricFlow.{u} I}
    (A : F.RegularChart) (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {s : ℝ} (hs : s ∈ A.openTimes) (X : F.SpaceTime) (prior : s < X.time)
    (U : TopologicalSpace.Opens A.Carrier) [SigmaCompactSpace U] :
    let e := A.slice ⟨s,hs.1⟩ ∘ (Subtype.val : U → A.Carrier)
    let k (y : U) := F.regularPartHeatKernel X (A.toSpaceTime (y.val,⟨s,hs.1⟩))
    let μ := F.kernel ⟨s,A.times_subset hs.1⟩ X.time prior.le X.point
    ∀ᵐ x ∂μ.comap e, 0 < k x := by
  intro e k μ
  let : BorelSpace U := ⟨rfl⟩
  obtain ⟨cont,_,density⟩ := closedRegularChart_native_open_domain_kernel_density A hI past hs X
    prior U
  rw [density,ae_withDensity_iff cont.measurable.ennreal_ofReal]
  exact ae_of_all _ fun x hx => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)

/-- Equality of the normalized ordinary-kernel laws gives equality of the
physical logarithmic integrals and equivalence of integrability. Zero has no
source law mass. The equality of laws also proves this on the target side. -/
theorem closedHeatLaw_physical_log_integrals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → ℝ) (g : Y → ℝ) (mf : Measurable f)
    (mg : Measurable g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (live : ∀ᵐ x ∂μ, f x ≠ 0)
    (law : μ.map (fun x => a ^ 2 * f x) = ν.map (fun y => b ^ 2 * g y)) :
    let p (x : X) := -Real.log (f x) - 2 * Real.log a
    let q (y : Y) := -Real.log (g y) - 2 * Real.log b
    (Integrable p μ ↔ Integrable q ν) ∧ (∫ x, p x ∂μ) = ∫ y, q y ∂ν := by
  intro p q
  let F (x : X) := a ^ 2 * f x
  let G (y : Y) := b ^ 2 * g y
  have mF : Measurable F := measurable_const.mul mf
  have mG : Measurable G := measurable_const.mul mg
  have zF : ∀ᵐ z ∂μ.map F, z ≠ 0 := by
    apply (ae_map_iff mF.aemeasurable (measurableSet_singleton 0).compl).mpr
    exact live.mono fun x hx => mul_ne_zero (pow_ne_zero 2 ha.ne') hx
  have zG : ∀ᵐ y ∂ν, g y ≠ 0 := by
    rw [law] at zF
    have z := (ae_map_iff mG.aemeasurable (measurableSet_singleton 0).compl).mp zF
    exact z.mono fun y hy h => hy (by simp [G,h])
  let H (z : ℝ) := -Real.log z
  have pEq : p =ᵐ[μ] H ∘ F := by
    filter_upwards [live] with x hx
    simp only [p,H,F,comp_apply,Real.log_mul (pow_ne_zero 2 ha.ne') hx,Real.log_pow]
    push_cast
    ring
  have qEq : q =ᵐ[ν] H ∘ G := by
    filter_upwards [zG] with y hy
    simp only [q,H,G,comp_apply,Real.log_mul (pow_ne_zero 2 hb.ne') hy,Real.log_pow]
    push_cast
    ring
  obtain ⟨int,expected⟩ := closedLine_integral_of_equal_density_laws μ ν F G mF mG law H
    Real.measurable_log.neg
  exact ⟨(integrable_congr pEq).trans (int.trans (integrable_congr qEq).symm),
    (integral_congr_ae pEq).trans (expected.trans (integral_congr_ae qEq).symm)⟩

/-- The actual frozen all-slice pointed Nash entropies coincide for two arbitrary
pole and earlier-time pairs when their dimensionless kernel distributions agree
and the first transition gives its density-zero set no mass. -/
theorem ambientPointedNashBefore_eq_of_normalized_ordinary_kernel_law {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (X Y : Q.flow.SpaceTime)
    (s : Iio (X.time : ℝ)) (t : Iio (Y.time : ℝ)) :
    let s' : Q.times := ⟨s,full.ge ((show (s : ℝ) < X.time from s.2).le.trans
      (Q.subset X.time.2))⟩
    let t' : Q.times := ⟨t,full.ge ((show (t : ℝ) < Y.time from t.2).le.trans
      (Q.subset Y.time.2))⟩
    let μ := Q.flow.kernel s' X.time s.2.le X.point
    let ν := Q.flow.kernel t' Y.time t.2.le Y.point
    let k (x : Q.flow.Slice s') := Q.flow.regularPartHeatKernel X ⟨s',x⟩
    let l (y : Q.flow.Slice t') := Q.flow.regularPartHeatKernel Y ⟨t',y⟩
    let a := 4*Real.pi*((X.time : ℝ)-s)
    let b := 4*Real.pi*((Y.time : ℝ)-t)
    (∀ᵐ x ∂μ, k x ≠ 0) → μ.map (fun x => a ^ 2 * k x) = ν.map (fun y => b ^ 2 * l y) →
      ambientPointedNashBefore Q full X s = ambientPointedNashBefore Q full Y t := by
  intro s' t' μ ν k l a b live law
  have past (q : ℝ) (hq : q ∈ Q.times) : ∃ r ∈ Q.times, r < q :=
    ⟨q-1,full.ge ((sub_one_lt q).le.trans (full.le hq)),sub_one_lt q⟩
  have hI : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
  have ap : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr s.2)
  have bp : 0 < b := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr t.2)
  have equal := closedHeatLaw_physical_log_integrals μ ν k l
    (closedSlice_measurable_ordinary_kernel hI past X s')
    (closedSlice_measurable_ordinary_kernel hI past Y t') ap bp live law
  exact congrArg (fun v : ℝ => v-2) equal.2

end RicciFlow.VolumeDichotomy
