/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryDensityOnMatchedAmbientCharts

/-! # The original pointed Nash entropy on exhausting matched characteristic charts

Bamler III v2, proof of `Thm_limit_from_selfsimilar`. The ordinary heat
distributions are compared on the same two slices as the ambient entropy.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- Disjoint regular pieces can vary with the approximation index. If their
matched dimensionless heat laws agree and their total omitted source mass
vanishes, the frozen four-dimensional pointed Nash entropies are equal.
No separate regularity, full-measure, or positivity assertion about the
target density is needed at this step. -/
theorem ambientPointedNashBefore_eq_of_exhausting_regular_pieces {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (X Y : Q.flow.SpaceTime)
    (s : Iio (X.time : ℝ)) (t : Iio (Y.time : ℝ))
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] :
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
    ∀ (S : (n : ℕ) → ι n → Set (Q.flow.Slice s')) (T : (n : ℕ) → ι n → Set (Q.flow.Slice t')),
      (∀ n i, MeasurableSet (S n i)) → (∀ n i, MeasurableSet (T n i)) →
      (∀ n, Pairwise (Disjoint on S n)) → (∀ n, Pairwise (Disjoint on T n)) →
      (∀ n i, ∃ (C : Q.flow.RegularChart) (hs : (s : ℝ) ∈ C.openTimes) (U : Opens C.Carrier),
        S n i ⊆ range (C.slice ⟨s,hs.1⟩ ∘ (Subtype.val : U → C.Carrier))) →
      Tendsto (fun n => μ (⋃ i, S n i)ᶜ) atTop (𝓝 0) →
      (∀ n i, (μ.restrict (S n i)).map (fun x => a ^ 2 * k x) =
        (ν.restrict (T n i)).map (fun y => b ^ 2 * l y)) →
      ambientPointedNashBefore Q full X s = ambientPointedNashBefore Q full Y t := by
  intro s' t' μ ν k l a b S T mS mT dS dT chart loss each
  have past (q : ℝ) (hq : q ∈ Q.times) : ∃ r ∈ Q.times, r < q :=
    ⟨q-1,full.ge ((sub_one_lt q).le.trans (full.le hq)),sub_one_lt q⟩
  have hI : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
  have : IsProbabilityMeasure μ := (Q.flow.markov s' X.time s.2.le).isProbabilityMeasure X.point
  have : IsProbabilityMeasure ν := (Q.flow.markov t' Y.time t.2.le).isProbabilityMeasure Y.point
  let F (x : Q.flow.Slice s') := a^2 * k x
  let G (y : Q.flow.Slice t') := b^2 * l y
  have mF : Measurable F :=
    measurable_const.mul (closedSlice_measurable_ordinary_kernel hI past X s')
  have mG : Measurable G :=
    measurable_const.mul (closedSlice_measurable_ordinary_kernel hI past Y t')
  apply ambientPointedNashBefore_eq_of_normalized_ordinary_kernel_law Q full X Y s t
  · apply closedHeatLaw_ae_of_exhausting_chart_families μ S mS loss
    intro n i
    obtain ⟨C,hs,U,inside⟩ := chart n i
    let : SigmaCompactSpace U := RegularChart.sigmaCompactSpace_opens C U
    exact (closedRegularChart_ambient_kernel_pos_ae_on_piece C hI past hs X s.2 U (S n i)
      inside).mono fun x hx => hx.ne'
  · apply closedHeatLaw_eq_of_vanishing_source_loss μ ν F G mF mG (fun n => ⋃ i, S n i)
      (fun n => ⋃ i, T n i) (fun n => MeasurableSet.iUnion (mS n)) loss
    intro n
    exact closedHeatLaw_disjoint_chart_union μ ν F G mF mG (S n) (T n) (dS n) (dT n)
      (mS n) (mT n) (each n)

end RicciFlow.VolumeDichotomy
