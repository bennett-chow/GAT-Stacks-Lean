/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNashFromDistinguishedCharacteristicExhaustion
import RicciFlow.VolumeDichotomy.ClosedActualKernelTimeRestriction

/-! # The Nash comparison on a physical window gives the original whole-flow quantity -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- An exhaustion and paired laws constructed in a single open time window
identify the two pointed entropies of the original flow at the included poles. -/
theorem ambientPointedNashBefore_eq_of_window_characteristic_domains {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) {J : Set ℝ}
    (inc : J ⊆ Q.times) (hJ : J.OrdConnected) (past : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (op : IsOpen (Subtype.val ⁻¹' J : Set Q.times))
    (X Y : (Q.flow.restrict inc).SpaceTime) (s t : J) (sx : s < X.time) (ty : t < Y.time)
    {U : ℕ → ℕ → Type*}
    (e : (n i : ℕ) → U n i → (Q.flow.restrict inc).Slice s)
    (k : (n i : ℕ) → U n i → (Q.flow.restrict inc).Slice t)
    (me : ∀ n i, MeasurableSet (range (e n i))) (mk : ∀ n i, MeasurableSet (range (k n i)))
    (ids : ∀ n i j x y, e n i x = e n j y ↔ k n i x = k n j y)
    (chart : ∀ n i, ∃ (A : (Q.flow.restrict inc).RegularChart) (hs : (s : ℝ) ∈ A.openTimes)
      (V : Opens A.Carrier), range (e n i) ⊆
        range (A.slice ⟨s, hs.1⟩ ∘ (Subtype.val : V → A.Carrier)))
    (loss : Tendsto (fun n => ((Q.conjugate.restrict Q.flow inc).probability s :
      Measure ((Q.flow.restrict inc).Slice s)) (⋃ i, range (e n i))ᶜ) atTop (𝓝 0)) :
    let F := Q.flow.restrict inc
    let μ := F.kernel s X.time sx.le X.point
    let ν := F.kernel t Y.time ty.le Y.point
    let a := 4*Real.pi*((X.time : ℝ)-s)
    let b := 4*Real.pi*((Y.time : ℝ)-t)
    (∀ n i (C : Set (U n i)), (μ.restrict (e n i '' C)).map
      (fun y => a^2 * F.regularPartHeatKernel X ⟨s,y⟩) =
      (ν.restrict (k n i '' C)).map (fun z => b^2 * F.regularPartHeatKernel Y ⟨t,z⟩)) →
    ambientPointedNashBefore Q full (Q.flow.restrictSpaceTimeEquiv inc X).val ⟨s,sx⟩ =
      ambientPointedNashBefore Q full (Q.flow.restrictSpaceTimeEquiv inc Y).val ⟨t,ty⟩ := by
  intro F μ ν a b law
  let lift (x : F.SpaceTime) := (Q.flow.restrictSpaceTimeEquiv inc x).val
  have before (q : ℝ) (hq : q ∈ Q.times) : ∃ r ∈ Q.times, r < q :=
    ⟨q-1,full.ge ((sub_one_lt q).le.trans (full.le hq)),sub_one_lt q⟩
  have left (r : J) := isLeftAccumulationTime_of_leftOpen hJ past r.2
  refine ambientPointedNashBefore_eq_of_distinguished_characteristic_exhaustion Q full
    (lift X) (lift Y) ⟨s,sx⟩ ⟨t,ty⟩ e k me mk ids ?_ loss ?_
  · intro n i
    obtain ⟨A,hs,V,cover⟩ := chart n i
    let B := A.liftTimeRestrictionOfLeftAccumulation op left
    have hm : J ∈ 𝓝[Q.times] (s : ℝ) := preimage_coe_mem_nhds_subtype.mp
      (op.mem_nhds (show (⟨s,inc s.2⟩ : Q.times) ∈ Subtype.val ⁻¹' J from s.2))
    have eq : 𝓝[J] (s : ℝ) = 𝓝[Q.times] (s : ℝ) := by
      simpa only [inter_eq_right.mpr inc] using nhdsWithin_inter_of_mem' hm
    exact ⟨B, ⟨hs.1,eq ▸ hs.2⟩, V, cover⟩
  · intro n i C
    have transfer (p q : F.SpaceTime) : F.regularPartHeatKernel p q =
        Q.flow.regularPartHeatKernel (lift p) (lift q) :=
      closedLimit_regularPartHeatKernel_restrict_time Q.flow inc (full.symm ▸ ordConnected_Iic)
        before hJ past op p q
    have rows := law n i C
    simp_rw [transfer] at rows
    exact rows

end RicciFlow.VolumeDichotomy
