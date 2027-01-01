/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Spacetime
import Mathlib.Analysis.Complex.Exponential

/-!
# Space-time regularity of actual Riemannian distance

A two-time exponential distance comparison gives an explicit joint variation
bound on every initial-metric ball. It implies local Lipschitz regularity in each
space-time chart and joint continuity on the closed comparison slab, including
both endpoints. The family need not separately be time-smooth or complete.

Preconnectedness ensures that actual Riemannian distances are finite before
real values are taken. Chart regularity and continuity use a regular topology;
the elementary distance bound does not require that additional instance.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]

private theorem exp_mul_sub_one_le {K R d : ℝ} (hK : 0 ≤ K)
    (hd : d ∈ Icc (0 : ℝ) R) :
    Real.exp (K * d) - 1 ≤ K * Real.exp (K * R) * d := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * d)))
    (Real.exp_pos (K * d)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have he : Real.exp (K * d) ≤ Real.exp (K * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd.2 hK)
  calc
    Real.exp (K * d) - 1 ≤ K * d * Real.exp (K * d) := by linarith
    _ ≤ K * d * Real.exp (K * R) := mul_le_mul_of_nonneg_left he (mul_nonneg hK hd.1)
    _ = K * Real.exp (K * R) * d := by ring

private theorem real_distance_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (p q : M) :
    (riemannianEDistOf (g s) p q).toReal ≤
      Real.exp (K * |s - t|) * (riemannianEDistOf (g t) p q).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top (g t) p q))
    (hcmp s hs t ht p q)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

/-- An exponential distance comparison gives a uniform space-time variation bound on
an initial-metric ball. All distances belong to the actual input metric family. -/
theorem distance_spacetime_bound_of_exp_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {a b K R : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (p x y : M) (hx : x ∈ riemannianClosedBallOf (g a) p R)
    (hy : y ∈ riemannianClosedBallOf (g a) p R)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |(riemannianEDistOf (g s) p x).toReal - (riemannianEDistOf (g t) p y).toReal| ≤
      Real.exp (K * (b - a)) * (riemannianEDistOf (g a) x y).toReal +
        K * Real.exp (K * (b - a)) ^ 2 * R * |s - t| := by
  let A := Real.exp (K * (b - a))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have htime {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      |u - v| ∈ Icc (0 : ℝ) (b - a) := by
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_sub_le_iff]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hexp {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      Real.exp (K * |u - v|) ≤ A :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htime hu hv).2 hK)
  have hball (z : M) (hz : z ∈ riemannianClosedBallOf (g a) p R) :
      (riemannianEDistOf (g a) p z).toReal ≤ R := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq (ENNReal.toReal_ofReal hR)
  have hbound (z : M) (hz : z ∈ riemannianClosedBallOf (g a) p R)
      {u : ℝ} (hu : u ∈ Icc a b) :
      (riemannianEDistOf (g u) p z).toReal ≤ A * R := by
    calc
      _ ≤ Real.exp (K * |u - a|) * (riemannianEDistOf (g a) p z).toReal :=
        real_distance_comparison g hcmp hu ha p z
      _ ≤ A * (riemannianEDistOf (g a) p z).toReal :=
        mul_le_mul_of_nonneg_right (hexp hu ha) ENNReal.toReal_nonneg
      _ ≤ A * R := mul_le_mul_of_nonneg_left (hball z hz) hA
  have hstep (z w : M) (hw : w ∈ riemannianClosedBallOf (g a) p R)
      {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      (riemannianEDistOf (g u) p z).toReal - (riemannianEDistOf (g v) p w).toReal ≤
        A * (riemannianEDistOf (g a) z w).toReal + K * A ^ 2 * R * |u - v| := by
    have htri := riemannianEDistOf_toReal_triangle (g u) p w z
      (riemannianEDistOf_ne_top (g u) p w) (riemannianEDistOf_ne_top (g u) w z)
    rw [riemannianEDistOf_comm (g u) w z] at htri
    have hspace : (riemannianEDistOf (g u) z w).toReal ≤
        A * (riemannianEDistOf (g a) z w).toReal :=
      (real_distance_comparison g hcmp hu ha z w).trans
        (mul_le_mul_of_nonneg_right (hexp hu ha) ENNReal.toReal_nonneg)
    have he0 : 0 ≤ Real.exp (K * |u - v|) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hK (abs_nonneg _)))
    have htime' := real_distance_comparison g hcmp hu hv p w
    have he := exp_mul_sub_one_le hK (htime hu hv)
    have hprod := mul_le_mul_of_nonneg_left (hbound w hw hv) he0
    have hprod' := mul_le_mul_of_nonneg_right he (mul_nonneg hA hR)
    dsimp only [A] at hprod'
    dsimp only [A]
    dsimp only [A] at hspace hprod
    nlinarith only [htri, hspace, htime', hprod, hprod']
  rw [abs_le]
  constructor
  · have h := hstep y x hx ht hs
    rw [riemannianEDistOf_comm (g a) y x, abs_sub_comm t s] at h
    linarith only [h]
  · exact hstep x y hy hs ht

/-- Exponential comparison makes actual distance locally Lipschitz in each space-time
chart on the closed time slab. No time smoothness of the family is additionally assumed. -/
theorem locallyLipschitzOn_chart_distance_of_exp_comparison [RegularSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (p α : M) :
    LocallyLipschitzOn (Icc a b ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E => (riemannianEDistOf (g z.1) p ((extChartAt I α).symm z.2)).toReal) := by
  let A := Real.exp (K * (b - a))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  let ell : M × Icc a b → ℝ := fun z => (riemannianEDistOf (g z.2) p z.1).toReal
  have hell : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (g a) p R,
      ∀ y ∈ riemannianClosedBallOf (g a) p R,
      ∀ s t : Icc a b, |ell (x, s) - ell (y, t)| ≤
        (L : ℝ) * ((riemannianEDistOf (g a) x y).toReal + |(s : ℝ) - t|) := by
    intro R hR
    have hB : 0 ≤ K * A ^ 2 * R := mul_nonneg (mul_nonneg hK (sq_nonneg _)) hR
    refine ⟨⟨A + K * A ^ 2 * R, add_nonneg hA hB⟩, ?_⟩
    intro x hx y hy s t
    have h := distance_spacetime_bound_of_exp_comparison g hab hK hR hcmp p x y hx hy s.2 t.2
    change |ell (x, s) - ell (y, t)| ≤
      A * (riemannianEDistOf (g a) x y).toReal + K * A ^ 2 * R * |(s : ℝ) - t| at h
    change |ell (x, s) - ell (y, t)| ≤
      (A + K * A ^ 2 * R) * ((riemannianEDistOf (g a) x y).toReal + |(s : ℝ) - t|)
    nlinarith only [h, mul_nonneg hB (ENNReal.toReal_nonneg (a := riemannianEDistOf (g a) x y)),
      mul_nonneg hA (abs_nonneg ((s : ℝ) - t))]
  have hc := locallyLipschitzOn_comp_extChartAt_symm_of_spacetime_bounds
    (g a) p hab ell hell α
  have hc' := hc.mono (show Icc a b ×ˢ (extChartAt I α).target ⊆
    univ ×ˢ (extChartAt I α).target from fun _ hz => ⟨mem_univ _, hz.2⟩)
  intro z hz
  obtain ⟨L, u, hu, hlu⟩ := hc' hz
  refine ⟨L, u ∩ (Icc a b ×ˢ (extChartAt I α).target),
    inter_mem hu self_mem_nhdsWithin, ?_⟩
  intro x hx y hy
  simpa only [ell, projIcc_of_mem hab hx.2.1, projIcc_of_mem hab hy.2.1] using hlu hx.1 hy.1

/-- Actual distance is jointly continuous through both ends of a slab with exponential
metric-distance comparison. The endpoint statement uses the subspace topology. -/
theorem continuousOn_spacetime_distance_of_exp_comparison [RegularSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (p : M) :
    ContinuousOn (fun z : ℝ × M => (riemannianEDistOf (g z.1) p z.2).toReal)
      (Icc a b ×ˢ univ) := by
  intro z hz
  let e := extChartAt I z.2
  have hcoord : ContinuousOn (fun w : ℝ × M => (w.1, e w.2)) (Icc a b ×ˢ e.source) :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt z.2).comp continuous_snd.continuousOn (fun _ hw => hw.2))
  have hc :=
    (locallyLipschitzOn_chart_distance_of_exp_comparison g hab hK hcmp p z.2).continuousOn.comp
    hcoord (fun _ hw => ⟨hw.1, e.map_source hw.2⟩)
  have hc' : ContinuousOn (fun w : ℝ × M => (riemannianEDistOf (g w.1) p w.2).toReal)
      (Icc a b ×ˢ e.source) := by
    apply hc.congr
    intro w hw
    change (riemannianEDistOf (g w.1) p w.2).toReal =
      (riemannianEDistOf (g w.1) p (e.symm (e w.2))).toReal
    rw [e.left_inv hw.2]
  apply (hc' z ⟨hz.1, mem_extChartAt_source z.2⟩).mono_of_mem_nhdsWithin
  have he : {w : ℝ × M | w.2 ∈ e.source} ∈ 𝓝 z :=
    continuous_snd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) z.2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds he] with w hw hwe
  exact ⟨hw.1, hwe⟩

end RicciFlow.Geometry.Metric
