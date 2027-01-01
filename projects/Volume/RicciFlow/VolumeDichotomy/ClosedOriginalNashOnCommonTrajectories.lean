/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryLawOnDistinguishedTrajectories
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularAnchorAtProportionalAge
import RicciFlow.VolumeDichotomy.ClosedPhysicalNashFromNormalizedLaw

/-! # Original pointed Nash entropies from two densities along common trajectories -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf

/-- If the actual ordinary and distinguished densities have the four-dimensional
scaling law along the same full-measure family at two earlier slices, the pointed Nash
entropies of the two poles agree on the original closed presentation's clock. -/
theorem original_pointed_nash_eq_on_common_full_measure_trajectories
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h) (p q : (P.originalOpenPairs none).flow.SpaceTime)
    (s t : (P.originalOpenPairs none).times) (sp : (s : ℝ) < p.time) (tq : (t : ℝ) < q.time)
    {U : Type*} [MeasurableSpace U] (law : Measure U)
    (e : U → SliceManifold (P.originalOpenPairs none).flow s 4)
    (j : U → SliceManifold (P.originalOpenPairs none).flow t 4)
    (me : Measurable e) (mj : Measurable j) :
    let S := P.originalOpenPairs none
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let i := SliceManifold.toSlice (F := S.flow) (n := 4) s.2
    let l := SliceManifold.toSlice (F := S.flow) (n := 4) t.2
    let a := 4*Real.pi*((p.time : ℝ)-s)
    let b := 4*Real.pi*((q.time : ℝ)-t)
    let k (x : S.flow.Slice s) := S.flow.regularPartHeatKernel p ⟨s,x⟩
    let v (y : S.flow.Slice t) := S.flow.regularPartHeatKernel q ⟨t,y⟩
    let d := nonterminalDensity ord S.conjugate
    law.map (i ∘ e) = (S.conjugate.probability s : Measure _) →
    law.map (l ∘ j) = (S.conjugate.probability t : Measure _) →
    (∀ᵐ x ∂law, a^2*k (i (e x)) = b^2*v (l (j x))) →
    (∀ᵐ x ∂law, a^2*d (e x : S.flow.regularPart) = b^2*d (j x : S.flow.regularPart)) →
    ambientPointedNashBefore Q full (P.originalOpenPoint none p) ⟨s,sp⟩ =
      ambientPointedNashBefore Q full (P.originalOpenPoint none q) ⟨t,tq⟩ := by
  intro S ord i l a b k v d source target ordinary distinguished
  let : BorelSpace (SliceManifold S.flow s 4) := borelSpace_borelOf _
  have non := P.originalOpenPairs_nontrivial full none
  have time : S.times = Iio h := P.originalOpenPairs_times full none
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,time.ge ((sub_one_lt t).trans (time.le ht)),sub_one_lt t⟩
  have op : IsOpen S.times := time.symm ▸ isOpen_Iio
  let μ := S.flow.kernel s p.time sp.le p.point
  let ν := S.flow.kernel t q.time tq.le q.point
  let w (x : U) := ENNReal.ofReal (k (i (e x)) / d (e x : S.flow.regularPart))
  let z (x : U) := ENNReal.ofReal (v (l (j x)) / d (j x : S.flow.regularPart))
  let m := law.withDensity w
  have es := SliceManifold.measurableEmbedding_toSlice (F := S.flow) (n := 4) ord non s.2
  have et := SliceManifold.measurableEmbedding_toSlice (F := S.flow) (n := 4) ord non t.2
  have hi : Measurable (i ∘ e) := es.measurable.comp me
  have hl : Measurable (l ∘ j) := et.measurable.comp mj
  have ks (x : U) : k (i (e x)) = S.flow.regularPartHeatKernel p (e x : S.flow.regularPart) :=
    congrArg (S.flow.regularPartHeatKernel p) (SliceManifold.mk_toSlice s.2 (e x))
  have vt (x : U) : v (l (j x)) = S.flow.regularPartHeatKernel q (j x : S.flow.regularPart) :=
    congrArg (S.flow.regularPartHeatKernel q) (SliceManifold.mk_toSlice t.2 (j x))
  have ap : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr sp)
  have bp : 0 < b := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr tq)
  have same : w =ᵐ[law] z := by
    filter_upwards [ordinary,distinguished] with x ko de
    apply congrArg ENNReal.ofReal
    calc
      _ = (a^2*k (i (e x))) / (a^2*d (e x : S.flow.regularPart)) :=
        (mul_div_mul_left _ _ (pow_ne_zero 2 ap.ne')).symm
      _ = _ := by rw [ko,de,mul_div_mul_left _ _ (pow_ne_zero 2 bp.ne')]
  have sourceLaw : m.map (i ∘ e) = μ := by
    simpa only [m,w,ks] using closedSlice_ordinary_law_on_distinguished_trajectories S
      ord non past p s (op.interior_eq.symm ▸ s.2) sp 4 law e me source
  have targetLaw : m.map (l ∘ j) = ν := by
    dsimp only [m]
    rw [withDensity_congr_ae same]
    simpa only [z,vt] using closedSlice_ordinary_law_on_distinguished_trajectories S
      ord non past q t (op.interior_eq.symm ▸ t.2) tq 4 law j mj target
  have mk := closedSlice_measurable_ordinary_kernel ord past p s
  have mv := closedSlice_measurable_ordinary_kernel ord past q t
  have dw := (closedRegularSlice_ordinary_to_distinguished_density_ratio S ord non past
    p s (op.interior_eq.symm ▸ s.2) sp 4).1
  have mw : Measurable w := by
    simpa only [w,ks,d,Function.comp_apply] using (dw.measurable.comp me).ennreal_ofReal
  have live : ∀ᵐ x ∂μ, k x ≠ 0 := by
    rw [← sourceLaw]
    apply (ae_map_iff hi.aemeasurable ((measurableSet_singleton 0).preimage mk).compl).mpr
    apply (ae_withDensity_iff mw).mpr
    apply ae_of_all
    intro x nz zero
    change k (i (e x)) = 0 at zero
    exact nz (by dsimp only [w]; rw [zero,zero_div,ENNReal.ofReal_zero])
  have mf : Measurable (fun x => a^2*k x) := measurable_const.mul mk
  have mg : Measurable (fun y => b^2*v y) := measurable_const.mul mv
  have sameK : μ.map (fun x => a^2*k x) = ν.map (fun y => b^2*v y) := by
    rw [← sourceLaw,← targetLaw,Measure.map_map mf hi,Measure.map_map mg hl]
    exact Measure.map_congr (ordinary.filter_mono (withDensity_absolutelyContinuous law w).ae_le)
  have means := closedHeatLaw_physical_log_integrals μ ν k v mk mv ap bp live sameK
  rw [P.original_ambient_nash_eq_open_mean full p s sp,P.original_ambient_nash_eq_open_mean
    full q t tq]
  exact congrArg (fun z : ℝ => z-2) means.2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
