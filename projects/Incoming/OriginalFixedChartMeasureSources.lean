/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedChartMeasure
import OriginalFixedOverlapSources

/-! # Fixed-class oscillation from two local ball means -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The radii are fixed before the potentials. First moments use
a ball of radius 3r, and exponential mass uses radius r. The centers
of both balls can vary throughout the inner core. -/
def nativeFixedLocalMeanContract : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (P : ℝ), 0 < P →
    ∀ R : (M → ℝ) → ℝ → Prop,
    (∀ x : M, ∃ r : ℝ, 0 < r ∧
      let c := chartAt E x
      Metric.closedBall (c x) (4 * r) ⊆ c.target ∧
      ∀ (v : M → ℝ) (W : ℝ), R v W → Continuous v → (∀ y, 0 ≤ v y ∧ v y ≤ W) →
      ∀ z ∈ Metric.ball (c x) r,
        (∫ w in Metric.ball z (3 * r), v (c.symm w) ∂ρ) ≤
          ρ.real (Metric.ball (c x) (3 * r)) * (1 + v (c.symm z)) ∧
        (v (c.symm z) = W → ρ.real (Metric.ball (c x) r) / 2 ≤
          ∫ w in Metric.ball z r, Real.exp (-P * (W - v (c.symm w))) ∂ρ)) →
    ∃ C : ℝ, ∀ (v : M → ℝ) (W : ℝ), R v W → Continuous v → (∀ y, 0 ≤ v y ∧ v y ≤ W) →
      (∃ x, v x = 0) → (∃ y, v y = W) → W ≤ C

open Metric

private theorem ball_pull_mono {E M : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [TopologicalSpace M]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (c : OpenPartialHomeomorph M E)
    {x z y : E} {r s t : ℝ}
    (ht : closedBall x t ⊆ c.target) (h₁ : ball y r ⊆ ball z s)
    (h₂ : ball z s ⊆ closedBall x t) (f : M → ℝ) (hf : Continuous f) (hn : ∀ w, 0 ≤ f w) :
    (∫ u in ball y r, f (c.symm u) ∂ρ) ≤ ∫ u in ball z s, f (c.symm u) ∂ρ := by
  have hi : IntegrableOn (fun u => f (c.symm u)) (ball z s) ρ :=
    ((hf.comp_continuousOn (c.continuousOn_symm.mono ht)).integrableOn_compact
      (isCompact_closedBall x t)).mono_set h₂
  exact setIntegral_mono_set hi (Eventually.of_forall fun u => hn _) h₁.eventuallyLE

/-- The chart measure on twice the radius is large enough for
the exponential test and small enough for the first moment. -/
theorem native_fixed_local_mean : nativeFixedLocalMeanContract := by
  classical
  intro E M _ _ _ _ _ _ _ _ _ _ ρ _ P hp R hall
  choose r hr ht h using hall
  let c (x : M) := chartAt E x
  let o (x : M) := c x x
  let U (x : M) := (c x).symm '' ball (o x) (r x)
  have ht₂ (x : M) : ball (o x) (2 * r x) ⊆ (c x).target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr x]))).trans
      (ht x)
  have hsub (x : M) : ball (o x) (r x) ⊆ ball (o x) (2 * r x) :=
    ball_subset_ball (by linarith [hr x])
  have hu (x : M) : IsOpen (U x) :=
    (c x).symm.isOpen_image_of_subset_source isOpen_ball ((hsub x).trans (ht₂ x))
  have hx (x : M) : x ∈ U x :=
    ⟨o x, mem_ball_self (hr x), (c x).left_inv (mem_chart_source E x)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  let N := Fintype.card (↥s)
  let e := (Fintype.equivFin (↥s)).symm
  let X (i : Fin N) := (e i).val
  have hc (y : M) : ∃ i, y ∈ U (X i) := by
    obtain ⟨x, hx'⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hxs, hy⟩ := mem_iUnion.mp hx'
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hxs⟩
    exact ⟨i, by rwa [show X i = x from congrArg Subtype.val hi]⟩
  let μ (i : Fin N) :=
    Measure.map (c (X i)).symm (ρ.restrict (ball (o (X i)) (2 * r (X i))))
  have hm (i : Fin N) :=
    native_fixed_chart_measure ρ (c (X i)) _ _ (ht₂ (X i))
  have : ∀ i, IsFiniteMeasure (μ i) := fun i => (hm i).1
  have ho (i j) (hij : (U (X i) ∩ U (X j)).Nonempty) : 0 < (μ i).real (U (X j)) := by
    obtain ⟨y, hy, hy'⟩ := hij
    exact (hm i).2.1 _ (hu _) ⟨y, image_mono (hsub _) hy, hy'⟩
  let d (i : Fin N) := ρ.real (ball (o (X i)) (3 * r (X i)))
  let b (i : Fin N) := ρ.real (ball (o (X i)) (r (X i))) / 2
  have hb (i : Fin N) : 0 < b i :=
    half_pos (ENNReal.toReal_pos (measure_ball_pos ρ _ (hr _)).ne' measure_ball_ne_top)
  obtain ⟨D, hd, hd', hb'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_all.mpr fun i => eventually_ge_atTop (d i)).and
      (eventually_all.mpr fun i => eventually_ge_atTop (b i)⁻¹))).exists
  obtain ⟨C, hC⟩ := native_fixed_oscillation (fun i => U (X i)) μ
    (fun _ => hu _) (fun i => ⟨_, hx (X i)⟩) (fun _ => (hu _).measurableSet)
    hc ho P D⁻¹ D hp (inv_pos.mpr hd) hd.le
  refine ⟨C, ?_⟩
  intro v W hR hv hv' hv₀ hv₁
  refine hC v W hv' hv₀ hv₁ ?_ ?_ ?_
  · intro i
    exact integrableOn_univ.mp
      (hv.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  · rintro i _ ⟨z, hz, rfl⟩
    let x := X i
    have he : dist z (o x) < r x := hz
    have h₁ : ball (o x) (2 * r x) ⊆ ball z (3 * r x) :=
      ball_subset_ball' (by rw [dist_comm]; linarith)
    have h₂ : ball z (3 * r x) ⊆ closedBall (o x) (4 * r x) :=
      (ball_subset_ball' (by linarith)).trans ball_subset_closedBall
    rw [show (∫ w, v w ∂μ i) = _ from (hm i).2.2 v hv]
    refine (ball_pull_mono ρ (c x) (ht x) h₁ h₂ v hv (fun w => (hv' w).1)).trans ?_
    exact ((h x v W hR hv hv' z hz).1).trans
      (mul_le_mul_of_nonneg_right (hd' i) (add_nonneg zero_le_one (hv' _).1))
  · rintro i _ ⟨z, hz, rfl⟩ hmax
    let x := X i
    have he : dist z (o x) < r x := hz
    have h₁ : ball z (r x) ⊆ ball (o x) (2 * r x) := ball_subset_ball' (by linarith)
    have h₂ : ball (o x) (2 * r x) ⊆ closedBall (o x) (4 * r x) :=
      (ball_subset_ball (by linarith [hr x])).trans ball_subset_closedBall
    let f (w : M) := Real.exp (-P * (W - v w))
    have hf : Continuous f := by unfold f; fun_prop
    refine ((inv_le_comm₀ hd (hb i)).mpr (hb' i)).trans ?_
    refine ((h x v W hR hv hv' z hz).2 hmax).trans ?_
    exact (ball_pull_mono ρ (c x) (ht x) h₁ h₂ f hf (fun w => (Real.exp_pos _).le)).trans
      ((hm i).2.2 f hf).symm.le

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_local_mean))

end DifferentialGeometry.PDE.RicciFlow
end
