/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSubmeanPeak
import OriginalChartErrorSources

/-! # Constancy on a finite union of piece closures -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Local probability submeans on the pieces, and fixed-radius estimates
for approximating tests at their closure points. Singletons are allowed.
Ordinary preconnectedness of the whole fiber is a separate input. -/
def nativeFiberConstancyContract : Prop :=
  ∀ {R : Type*} [MetricSpace R] [CompactSpace R] [MeasurableSpace R] [BorelSpace R]
    (F : Set R) (v : R → ℝ), IsPreconnected F → Measurable v →
    UpperSemicontinuousOn v F → ∀ {ι : Type*} [Finite ι] (S : ι → Set R),
    F = ⋃ i, closure (S i) →
    (∀ i, IsPreconnected (S i)) →
    (∀ i, ∀ x ∈ closure (S i), nativePeakTests (S i) v x) →
    (∀ i, ∀ y ∈ S i, ∃ μ : Measure R, IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ S i) ∧ μ.support ∈ 𝓝[S i] y ∧
      Integrable v μ ∧ v y ≤ ∫ z, v z ∂μ) →
    ∀ x ∈ F, ∀ y ∈ F, v x = v y

private theorem closure_ge {R : Type*} [MetricSpace R] {S T : Set R} {v : R → ℝ}
    {M : ℝ} (hv : UpperSemicontinuousOn v T) (hst : S ⊆ T)
    (h : ∀ z ∈ S, v z = M) {y : R} (hy : y ∈ T) (hc : y ∈ closure S) : M ≤ v y :=
  hv.frequently y hy M (frequently_nhdsWithin_iff.mpr
    ((mem_closure_iff_frequently.mp hc).mono fun z hz => ⟨(h z hz).ge, hst hz⟩))

private theorem propagate_max {R : Type*} [MetricSpace R] [MeasurableSpace R]
    [BorelSpace R] {S : Set R} {v : R → ℝ} {M : ℝ}
    (hs : IsPreconnected S) (hv : UpperSemicontinuousOn v S)
    (hmax : ∀ y ∈ S, v y ≤ M)
    (hp : ∀ y ∈ S, ∃ μ : Measure R, IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ S) ∧ μ.support ∈ 𝓝[S] y ∧
      Integrable v μ ∧ v y ≤ ∫ z, v z ∂μ)
    {x : R} (hx : x ∈ S) (he : v x = M) : ∀ y ∈ S, v y = M := by
  have hlocal : ∀ y ∈ S, ∀ᶠ z in 𝓝[S] y, (v y = M ↔ v z = M) := by
    intro y hy
    by_cases hyM : v y = M
    · obtain ⟨μ, hμ, ha, hu, hi, hm⟩ := hp y hy
      rw [hyM] at hm
      have hn : 0 ≤ᵐ[μ] fun z => M - v z :=
        ha.mono fun z hz => sub_nonneg.mpr (hmax z hz)
      have hzero : ∫ z, M - v z ∂μ = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae hn)
        rw [integral_sub (integrable_const M) hi]
        simpa using sub_nonpos.mpr hm
      have heq := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const M).sub hi)).mp hzero
      let H := {z | z ∈ S ∧ v z = M}
      have hH : ∀ᵐ z ∂μ, z ∈ H :=
        (ha.and heq).mono fun _ hz => ⟨hz.1, (sub_eq_zero.mp hz.2).symm⟩
      have hc : μ.support ⊆ closure H :=
        Measure.support_subset_of_isClosed isClosed_closure (hH.mono fun _ hz => subset_closure hz)
      filter_upwards [hu, self_mem_nhdsWithin] with z hz hzs
      exact iff_of_true hyM (le_antisymm (hmax z hzs)
        (closure_ge hv (fun _ h => h.1) (fun _ h => h.2) hzs (hc hz)))
    · filter_upwards [hv y hy M (lt_of_le_of_ne (hmax y hy) hyM)] with z hz
      exact iff_of_false hyM hz.ne
  intro y hy
  exact (hs.induction₂ (fun z w => v z = M ↔ v w = M) hlocal
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hx hy).mp he

/-- Propagate first on the connected smooth piece, then on its closure,
then through the finite cover of the preconnected fiber. -/
theorem native_fiber_constancy : nativeFiberConstancyContract := by
  intro R _ _ _ _ F v hF hmeas hv ι _ S hcover hconn htest hp
  have hc (i : ι) : ∀ y ∈ closure (S i), ∀ z ∈ closure (S i), v y = v z := by
    intro y hy z hz
    have hsub : closure (S i) ⊆ F := by
      rw [hcover]
      exact subset_iUnion (fun k => closure (S k)) i
    have hsc := hv.mono hsub
    obtain ⟨x, hx, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hy⟩
      isClosed_closure.isCompact hsc
    have hb : ∀ t ∈ S i, v t ≤ v x := fun _ ht => hm (subset_closure ht)
    obtain ⟨a, ha, he⟩ := native_submean_peak (S i) v x hmeas hb (htest i x hx)
    have hvx := propagate_max (hconn i) (hsc.mono subset_closure) hb (hp i) ha he
    have hall (w) (hw : w ∈ closure (S i)) : v w = v x :=
      le_antisymm (hm hw) (closure_ge hsc subset_closure hvx hw hw)
    exact (hall y hy).trans (hall z hz).symm
  have hlocal : ∀ x ∈ F, ∀ᶠ y in 𝓝[F] x, v x = v y := by
    intro x _
    have hu : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ closure (S i) → x ∈ closure (S i) := by
      apply eventually_all.mpr
      intro i
      by_cases hi : x ∈ closure (S i)
      · exact Eventually.of_forall fun _ _ => hi
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hi] with y hy
      exact fun h => False.elim (hy h)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyF
    rw [hcover] at hyF
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyF
    exact hc i x (hy i hi) y hi
  exact fun _ hx _ hy => hF.induction₂ (fun x y => v x = v y) hlocal
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hx hy

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fiber_constancy))

end DifferentialGeometry.PDE.RicciFlow
end
