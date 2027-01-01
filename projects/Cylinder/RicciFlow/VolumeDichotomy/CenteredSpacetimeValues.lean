/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredPotentialBoundsOnChart

/-! # Time-uniform centered potential control in actual two-sided charts -/

noncomputable section
open Filter Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem eventually_forall_of_all_selections {α β : Type*} {l : Filter α}
    (P : α → β → Prop) (h : ∀ b : α → β, ∀ᶠ i in l, P i (b i)) :
    ∀ᶠ i in l, ∀ b, P i b := by
  classical
  by_cases hβ : Nonempty β
  · let sel (i : α) := if h : ∃ b, ¬ P i b then h.choose else Classical.choice hβ
    filter_upwards [h sel] with i hi
    by_contra! hbad
    exact hbad.choose_spec (by simpa only [sel, dite_eq_left hbad] using hi)
  · exact Eventually.of_forall fun _ b => (hβ ⟨b⟩).elim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace CenteredSmoothFlowChart

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- On every fixed worldline in a smooth chart the scalar stays bounded
uniformly in the rows and in time throughout a smaller closed interval. -/
theorem exists_scalar_bound_on_worldline [NeZero (Module.finrank ℝ E)]
    {G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {x : ℕ → M}
    {h r R : ℝ} (hh : 0 < h) (c : CenteredSmoothFlowChart G x (-h) h (by linarith) r R)
    (y : c.domain.M) : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-(h/2)) (h/2),
      |metricScalarAt (G (c.seq n) s) (c.chartMap n y)| ≤ C := by
  let J := Icc (-(h / 2)) (h / 2)
  have hJI : J ⊆ Icc (-h) h := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let Q := fun n t => localPullMetric (G (c.seq n) t) (c.chartMap n) (c.localDiffeo n)
  let z := extChartAt 𝓘(ℝ, E) y y
  have hzt := (extChartAt 𝓘(ℝ, E) y).map_source (mem_extChartAt_source (I := 𝓘(ℝ, E)) y)
  have he := (extChartAt 𝓘(ℝ, E) y).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) y)
  obtain ⟨N,hN⟩ := uniform_metricScalar_jets_of_metric_convergence_on_closed_interval
    c.flow c.solution (a := -h) (c := -(h/2)) (b := h) (by linarith) (by linarith)
    Subset.rfl Subset.rfl Q c.domain.metric (J := J) isCompact_Icc
    (fun t ht => ⟨ht.1, (hJI ht).2⟩)
    (fun K hk j ε hε => eventually_atTop.mp ((c.convergence K hk j ε hε).mono
      fun n hn s hs => hn s (hJI hs))) y (K := {z}) isCompact_singleton
    (singleton_subset_iff.mpr hzt) 0 1 zero_lt_one
  have hsc : ContinuousOn (fun s => c.flow.scalar s y) J := by
    let v := fun s : ℝ => (s,y)
    have hv : Continuous v := continuous_id.prodMk continuous_const
    have hmap : MapsTo v J ((Icc (-h) h) ×ˢ (univ : Set c.domain.M)) :=
      fun s hs => ⟨hJI hs, mem_univ y⟩
    have hcomp := ContinuousOn.comp (g := fun q : ℝ × c.domain.M => c.flow.scalar q.1 q.2)
      (f := v) c.solution.scalarCont hv.continuousOn hmap
    exact hcomp
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hsc
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro s hs
  have hdiff := hN n hn s hs z (mem_singleton z)
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map,
    z, he, Q, metricScalarAt_localPull, Real.norm_eq_abs] at hdiff
  have hb : |metricScalarAt (c.flow.family.metric s) y| ≤ C := hC s hs
  let A := metricScalarAt (G (c.seq n) s) (c.chartMap n y)
  let B := metricScalarAt (c.flow.base.metric s) y
  change |A - B| ≤ 1 at hdiff
  change |B| ≤ C at hb
  calc |A| = |(A - B) + B| := by rw [sub_add_cancel]
    _ ≤ |A - B| + |B| := abs_add_le _ _
    _ ≤ C + 1 := by linarith only [hdiff,hb]

variable (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M}
  {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
  (hh : 0 < h) (hsmall : h < m / 4)
  (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
    (-h) h (by linarith) r R)

include hsmall in
theorem centered_time_derivative_uniform_on_worldline [NeZero (Module.finrank ℝ E)]
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (y : c.domain.M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-(h/2)) (h/2),
      |deriv (fun v => c.rowPotential hn n v y) s| < ε := by
  let J := Icc (-(h/2)) (h/2)
  let Q := fun n => metricScalarAt g (x (c.seq n))
  let F := fun n => f (x (c.seq n))
  obtain ⟨C,hC⟩ := c.exists_scalar_bound_on_worldline hh y
  have hall : ∀ᶠ n in atTop, ∀ t : J, |deriv (fun v => c.rowPotential hn n v y) t| < ε := by
    apply eventually_forall_of_all_selections
    intro b
    have ht := localSign_centered_time_derivative_tendsto_zero hn Q F (fun n => (b n).1)
      (fun n => c.chartMap n y) hm (L := h/2) (by linarith) (fun n => hfloor (c.seq n))
      (fun n => abs_le.mpr (b n).2) (fun n => by linarith [(b n).2.2])
      (hf.comp c.seq_strict.tendsto_atTop) (hq.comp c.seq_strict.tendsto_atTop)
      (hC.mono fun n h => h (b n).1 (b n).2)
    exact ht.abs.eventually_lt_const (by simpa using hε)
  exact hall.mono fun n h s hs => h ⟨s,hs⟩

include hsmall in
/-- A time-zero centered bound on the open patch extends along each worldline
to the whole smaller slab. All rows are evaluated on their original embeddings. -/
theorem centered_bounds_on_worldline [NeZero (Module.finrank ℝ E)]
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (y : c.domain.M) {K : ℝ} (hK : ∀ᶠ n in atTop, |c.rowPotential hn n 0 y| ≤ K) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-(h/2)) (h/2), |c.rowPotential hn n s y| ≤ K + h/2 := by
  let J := Icc (-(h/2)) (h/2)
  have h₀ : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hder := c.centered_time_derivative_uniform_on_worldline hn hm hfloor hh hsmall hf hq y
    zero_lt_one
  filter_upwards [hK,hder] with n hb hd
  intro s hs
  let u := fun v => c.rowPotential hn n v y
  have hdiff (t : ℝ) (ht : t ∈ J) : DifferentiableAt ℝ u t :=
    (localSign_centered_time_derivative hn (hm.trans_le (hfloor (c.seq n)))
      (by linarith [ht.2,hfloor (c.seq n)]) _ _).differentiableAt
  have hosc := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := deriv u) (fun t ht => (hdiff t ht).hasDerivAt.hasDerivWithinAt)
    (fun t ht => (hd t ht).le) h₀ hs
  simp only [Real.norm_eq_abs, sub_zero, one_mul] at hosc
  change |u s| ≤ K + h / 2
  calc |u s| = |(u s - u 0) + u 0| := by rw [sub_add_cancel]
    _ ≤ |u s - u 0| + |u 0| := abs_add_le _ _
    _ ≤ K + h/2 := by linarith [abs_le.mpr hs]

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy
