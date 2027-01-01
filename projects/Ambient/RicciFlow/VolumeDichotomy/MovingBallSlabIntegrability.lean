/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MovingBallMomentTransfer

/-! # Integrability on truncated moving-ball slabs and passage of curvature bounds -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
private theorem curvature_integrableOn_every_ball (hn : normalizedGradientRicciSoliton g f)
    [NeZero (Module.finrank ℝ E)] (p : M) (r ε : ℝ) (hε : ε < 1) :
    IntegrableOn (fun x => riemannNorm g x ^ (2-ε)) (riemannianBallOf g p r)
      (riemannianVolumeMeasure I M g) := by
  let R := max 1 r
  obtain ⟨A, _, hball⟩ := ball_subset_potential_sublevel hn p
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp
    ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop
      (A*R^2))
  have hsub : riemannianBallOf g p r ⊆ K := by
    intro x hx
    by_contra hnot
    have hfx : f x ≤ A*R^2 := hball R (le_max_left _ _)
      (riemannianBallOf_mono g p (le_max_right 1 r) hx)
    exact (not_lt_of_ge hfx) (hout hnot)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hr := Real.continuous_sqrt.comp (Tensor0SBundle.normSq0S_cont g (metricRm04 g))
  have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ 2-ε)).comp hr
  exact (hc.continuousOn.integrableOn_compact hK).mono_set hsub

/-- The ordinary moving-ball curvature mass is time-integrable on every compact
forward slab below extinction. This also makes its real-valued integral meaningful
before any uniform Bamler estimate is used. -/
theorem canonical_moving_ball_integrableOn_slab (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    {s ε : ℝ} (hs : s < 1) (hε : 0 < ε) (hε1 : ε < 1) :
    IntegrableOn (fun t => openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε)
      (Icc 0 s) volume := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let m := fun r => openBallCurvatureMoment g p r ε
  let R := fun t : ℝ => (1-t)^(-(1/2:ℝ))
  have hm : Monotone m := by
    intro r u hru
    exact setIntegral_mono_set (curvature_integrableOn_every_ball hn p u ε hε1)
      (.of_forall fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (.of_forall fun _ hx => riemannianBallOf_mono g p hru hx)
  have hnonneg (r : ℝ) : 0 ≤ m r :=
    integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hmeas : Measurable (fun t : ℝ => (1-t)^ε*m (R t)) := by
    apply Measurable.mul
    · fun_prop
    · apply hm.measurable.comp
      dsimp only [R]
      fun_prop
  have hi : IntegrableOn (fun t : ℝ => (1-t)^ε*m (R t)) (Icc 0 s) volume := by
    apply (integrableOn_const (μ := volume) (s := Icc 0 s) (C := m (R s))
      measure_Icc_lt_top.ne).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (α := ℝ))] with t ht
    have ht' : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _) (hnonneg _))]
    have hw := Real.rpow_le_one ht'.le (sub_le_self 1 ht.1) hε.le
    apply (mul_le_of_le_one_left (hnonneg _) hw).trans
    exact hm (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs) (by linarith [ht.2]) (by norm_num))
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (α := ℝ))] with t ht
  exact (canonical_unit_ball_curvature_moment hn hdim p hp (ht.2.trans_lt hs) ε).symm

/-- It suffices to bound the genuine time integrals with one constant per exponent.
The time measurability and integrability follow from the geometry. -/
theorem canonicalMovingBallMoment_of_uniform_integrals (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hb : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → s < 1 →
      (∫ t in Icc 0 s, openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε) ≤ C) :
    CanonicalMovingBallMomentStatement hn p := by
  intro ε hε hε1
  obtain ⟨C,hC⟩ := hb ε hε hε1
  exact ⟨C, fun s hs hs1 =>
    ⟨canonical_moving_ball_integrableOn_slab hn hdim p hp hs1 hε hε1,hC s hs hs1⟩⟩

end RicciFlow.VolumeDichotomy
