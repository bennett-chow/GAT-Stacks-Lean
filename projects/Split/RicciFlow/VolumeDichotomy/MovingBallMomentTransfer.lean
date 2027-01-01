/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalMovingBallMoment
import RicciFlow.VolumeDichotomy.MovingBallRadialSubstitution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # From uniform moving ordinary-ball estimates to the Li–Wang ball moment -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem time_integrable_of_uniform_slab_bound (u : ℝ → ℝ) (hu : ∀ t, 0 ≤ u t)
    {C : ℝ} (hb : ∀ s : ℝ, 0 ≤ s → s < 1 →
      IntegrableOn u (Icc 0 s) volume ∧ (∫ t in Icc 0 s, u t) ≤ C) :
    IntegrableOn u (Ico 0 1) volume := by
  let s := fun n : ℕ => 1-1/((n:ℝ)+1)
  have hs (n : ℕ) : 0 ≤ s n ∧ s n < 1 := by
    have hpos : 0 < (n:ℝ)+1 := by positivity
    have hle : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨sub_nonneg.mpr hle, sub_lt_self _ (one_div_pos.mpr hpos)⟩
  have ht : Tendsto s atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
    (fun n : ℕ => (hb (s n) (hs n).1 (hs n).2).1.mono_set Ioc_subset_Icc_self) ht
    (Eventually.of_forall fun n => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hu _), ← integral_Icc_eq_integral_Ioc]
      exact (hb (s n) (hs n).1 (hs n).2).2)
  exact (integrableOn_Icc_iff_integrableOn_Ico (μ := volume) (f := u)).mp
    ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume) (f := u)).mpr h)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The remaining fixed-model estimate for the closed-source route to Li–Wang II,
Corollary 6.24. For each exponent, the same constant bounds all forward slabs
with endpoint s<1. The balls are ordinary open balls in the moving metric. -/
def CanonicalMovingBallMomentStatement (hn : normalizedGradientRicciSoliton g f) (p : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → s < 1 →
    let u := fun t => openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε
    IntegrableOn u (Icc 0 s) volume ∧ (∫ t in Icc 0 s, u t) ≤ C

/-- All endpoints approaching extinction and all radii in the conclusion
use this same potential minimum. Self-similarity, time substitution, dyadic
growth and enlargement to the closed ball are supplied by the proof. -/
theorem liWangBallMoment_of_canonical_moving_balls (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hball : CanonicalMovingBallMomentStatement hn p) : LiWangBallMomentStatement g f := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  apply liWangBallMoment_of_selfsimilar_time_integrability hn p hp
  intro ε hε hε1
  obtain ⟨C, hC⟩ := hball ε hε hε1
  have hnonneg t : 0 ≤ openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε :=
    integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have h := time_integrable_of_uniform_slab_bound _ hnonneg hC
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (α := ℝ))] with t ht
  exact canonical_unit_ball_curvature_moment hn hdim p hp ht.2 ε

end RicciFlow.VolumeDichotomy
