/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistanceVariation
import RicciFlow.Geometry.Curvature.Bounds.RadialControl
import RicciFlow.Pseudolocality.Cutoff.WeakDistance
import RicciFlow.Pseudolocality.Cutoff.InitialGradient

/-!
# The same distance cutoff contains the negative-gap ball

The selected radial curvature control supplies endpoint-ball bounds while the
distance stays in its budget. A strict first-contact argument proves that it
stays there, using the actual flow and the same selected point and basepoint.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Cutoff
open RicciFlow.Geometry.Flow RicciFlow.Analysis RicciFlow.Analysis.Cutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

variable [NeZero (Module.finrank ℝ E)]

/-- The radial selection conclusion gives the actual backward distance estimate.
The strict numerical margin is the only continuation hypothesis; neither the
distance conclusion nor endpoint-ball curvature bounds are assumed. -/
theorem distance_le_of_radial_curvature_control
    {g : ℝ → SmoothRiemannianMetric I M} {T Q α A : ℝ}
    (hg : IsRicciFlowOn g (Icc 0 T))
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t))
    (hQ : 0 < Q) (hα : 0 < α) (hQT : α < Q * T)
    (hmargin : 5 * ((Module.finrank ℝ E : ℝ) - 1) * α < A - 1) (p q : M)
    (hcontrol : ∀ t ∈ Ioc 0 T, ∀ z : M,
      α < t * Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) →
      (riemannianEDistOf (g t) p z).toReal ≤
        (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q) :
    ∀ s ∈ Icc (T - α / (2 * Q)) T,
      (riemannianEDistOf (g s) p q).toReal ≤
        (riemannianEDistOf (g T) p q).toReal +
          (10 * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt Q) * (T - s) := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr hn
  have hA : 1 < A := by nlinarith [mul_nonneg hn0 hα.le]
  have hT : 0 < T := by nlinarith
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let L := α / (2 * Q)
  let C := 10 * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt Q
  let B := (A - 1) / Real.sqrt Q
  let f : ℝ → ℝ := fun τ => (riemannianEDistOf (g (T - τ)) p q).toReal
  have hL : 0 < L := by dsimp [L]; positivity
  have hLQ : L * (2 * Q) = α := div_mul_cancel₀ _ (by positivity)
  have hTL : 0 < T - L := by nlinarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbudget : C * L < B := by
    have heq : C * L = (5 * ((Module.finrank ℝ E : ℝ) - 1) * α) / Real.sqrt Q := by
      dsimp [C, L]
      field_simp
      nlinarith [Real.sq_sqrt hQ.le]
    rw [heq]
    exact div_lt_div_of_pos_right hmargin hsqrt
  let D := RealTimeInterval.closed 0 T hT.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hT)
  have hc : ContinuousOn f (Icc 0 L) := by
    apply continuousOn_backward_distance S hS
    · intro t ht
      change t ∈ Icc 0 T
      exact ⟨hTL.le.trans ht.1, by simpa only [sub_zero] using ht.2⟩
    · intro t ht
      exact hcomplete t ⟨hTL.le.trans ht.1, by simpa only [sub_zero] using ht.2⟩
  have hd : ∀ τ ∈ Ioo 0 L, f τ ≤ f 0 + B →
      DifferentialGeometry.PDE.RicciFlow.Extinction.Families.UpperRightDiniLE f τ C := by
    intro τ hτ hbarrier
    have ht : T - τ ∈ Icc (T - L) T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have ht0 : 0 < T - τ := hTL.trans_le ht.1
    apply upperRightDiniLE_distance_containment S hS
      (show T - τ ∈ D.regular from ⟨ht0, by linarith [hτ.1]⟩)
      (hcomplete _ ⟨ht0.le, ht.2⟩) hQ p q
    intro z hz
    apply RicciFlow.Geometry.Curvature.radial_curvature_bound_on_backward_window
      g hQ hα hQT p q hcontrol ht z
    have hd0 : 0 ≤ (riemannianEDistOf (g T) p q).toReal := ENNReal.toReal_nonneg
    dsimp only [f, B] at hbarrier
    rw [sub_zero] at hbarrier
    rcases hz with hp | hq
    · have hp' := ENNReal.toReal_lt_of_lt_ofReal hp
      have hdiv : 1 / Real.sqrt Q ≤ A / Real.sqrt Q :=
        div_le_div_of_nonneg_right hA.le hsqrt.le
      exact hp'.le.trans (by linarith)
    · have hq' := ENNReal.toReal_lt_of_lt_ofReal hq
      have htri := riemannianEDistOf_toReal_triangle (g (T - τ)) p q z
        (riemannianEDistOf_ne_top _ p q) (riemannianEDistOf_ne_top _ q z)
      have heq : (A - 1) / Real.sqrt Q + 1 / Real.sqrt Q = A / Real.sqrt Q := by ring
      linarith
  have hbound := le_linear_of_dini_bound_below_barrier hL.le hC hbudget hc hd
  intro s hs
  have hτ : T - s ∈ Icc 0 L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [f, C, sub_sub_cancel, sub_zero] using hbound (T - s) hτ

private theorem gap_distance_budget {n Γ A ε T Q α s d : ℝ} (hn : 1 ≤ n) (hΓ : 1 ≤ Γ)
    (hA : 67 * Γ * n ≤ A) (hε : 0 < ε) (hQ : 0 < Q) (hα1 : α ≤ 1)
    (hT : T ≤ ε ^ 2) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hwindow : T - s ≤ α / (2 * Q))
    (hd : d ≤ (2 * A + 1) * ε + (10 * (n - 1) * Real.sqrt Q) * (T - s)) :
    d + Real.sqrt (T - s) + 200 * Γ * n * Real.sqrt s ≤ 10 * A * ε := by
  have hn0 : 0 ≤ n - 1 := by linarith
  have hΓn : n ≤ Γ * n := by nlinarith
  have hgn : 0 ≤ 200 * Γ * n := by positivity
  have hΔ : 0 ≤ T - s := sub_nonneg.mpr hsT
  have hΔε : Real.sqrt (T - s) ≤ ε := by
    simpa only [Real.sqrt_sq hε.le] using
      Real.sqrt_le_sqrt (show T - s ≤ ε ^ 2 by linarith)
  have hsε : Real.sqrt s ≤ ε := by
    simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (hsT.trans hT)
  have hQΔ : Q * (T - s) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 2 * Q by positivity)).mp hwindow
    nlinarith
  have hQsqrt : Real.sqrt Q * (T - s) ≤ Real.sqrt (T - s) := by
    calc
      _ = (Real.sqrt Q * Real.sqrt (T - s)) * Real.sqrt (T - s) := by
        rw [mul_assoc, Real.mul_self_sqrt hΔ]
      _ = Real.sqrt (Q * (T - s)) * Real.sqrt (T - s) := by rw [Real.sqrt_mul hQ.le]
      _ ≤ 1 * Real.sqrt (T - s) := mul_le_mul_of_nonneg_right
        (by simpa using Real.sqrt_le_sqrt hQΔ) (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have htime : (10 * (n - 1) * Real.sqrt Q) * (T - s) ≤ 10 * (n - 1) * ε := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hQsqrt.trans hΔε)
      (show 0 ≤ 10 * (n - 1) by positivity)
  have hshift := mul_le_mul_of_nonneg_left hsε hgn
  have hcoef : (2 * A + 1) + 10 * (n - 1) + 1 + 200 * Γ * n ≤ 10 * A := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hcoef hε.le
  nlinarith

/-- The actual quintic cutoff equals one on every gap ball in the selected
backward window, and separately at the terminal pole. -/
theorem quintic_cutoff_eq_one_on_gap_ball_and_pole
    {g : ℝ → SmoothRiemannianMetric I M} {T Q α A Γ ε : ℝ}
    (hg : IsRicciFlowOn g (Icc 0 T))
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t))
    (hQ : 0 < Q) (hα : 0 < α) (hα1 : α ≤ 1) (hQT : α < Q * T)
    (hΓ : 1 ≤ Γ) (hA : 67 * Γ * (Module.finrank ℝ E : ℝ) ≤ A)
    (hε : 0 < ε) (hT : T ≤ ε ^ 2) (p q : M)
    (hbase : (riemannianEDistOf (g T) p q).toReal ≤ (2 * A + 1) * ε)
    (hcontrol : ∀ t ∈ Ioc 0 T, ∀ z : M,
      α < t * Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) →
      (riemannianEDistOf (g t) p z).toReal ≤
        (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q) :
    let h : ℝ → M → ℝ := fun t x => quinticProfile
      (((riemannianEDistOf (g t) p x).toReal +
        200 * Γ * (Module.finrank ℝ E : ℝ) * Real.sqrt t) / (10 * A * ε))
    (∀ s ∈ Icc (T - α / (2 * Q)) T, ∀ x ∈ riemannianBallOf (g s) q (Real.sqrt (T - s)),
      h s x = 1) ∧ h T q = 1 := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr hn
  have hΓn : (Module.finrank ℝ E : ℝ) ≤ Γ * (Module.finrank ℝ E : ℝ) := by nlinarith
  have hmargin : 5 * ((Module.finrank ℝ E : ℝ) - 1) * α < A - 1 := by
    have ha := mul_le_mul_of_nonneg_left hα1 hn0
    nlinarith
  have hApos : 0 < A := by nlinarith
  have hb : 0 < 10 * A * ε := by positivity
  have hdist := distance_le_of_radial_curvature_control hg hcomplete hQ hα hQT
    hmargin p q hcontrol
  have hleft : 0 < T - α / (2 * Q) := by
    have heq : (α / (2 * Q)) * (2 * Q) = α := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hbudget : ∀ s ∈ Icc (T - α / (2 * Q)) T,
      (riemannianEDistOf (g s) p q).toReal + Real.sqrt (T - s) +
        200 * Γ * (Module.finrank ℝ E : ℝ) * Real.sqrt s ≤ 10 * A * ε := by
    intro s hs
    apply gap_distance_budget hn hΓ hA hε hQ hα1 hT (hleft.le.trans hs.1) hs.2
      (by linarith [hs.1])
    exact (hdist s hs).trans (add_le_add hbase le_rfl)
  dsimp only
  constructor
  · intro s hs x hx
    have hx' := ENNReal.toReal_lt_of_lt_ofReal hx
    have htri := riemannianEDistOf_toReal_triangle (g s) p q x
      (riemannianEDistOf_ne_top _ p q) (riemannianEDistOf_ne_top _ q x)
    apply quinticProfile_eq_one
    apply (div_le_iff₀ hb).mpr
    have h := hbudget s hs
    linarith
  · apply quinticProfile_eq_one
    apply (div_le_iff₀ hb).mpr
    have h := hbudget T ⟨sub_le_self _ (by positivity), le_rfl⟩
    simpa only [sub_self, Real.sqrt_zero, add_zero, one_mul] using h

/-- Both the initial cutoff and its square root have the same explicit compact
support container, strictly inside the initial unit ball. -/
theorem quintic_initial_support_compactly_inside
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {b : ℝ} (hb : 0 < b) (hsmall : 2 * b < 1) :
    let K := riemannianClosedBallOf g p (2 * b)
    IsCompact K ∧ K ⊆ riemannianBallOf g p 1 ∧
      tsupport (fun x => quinticProfile ((riemannianEDistOf g p x).toReal / b)) ⊆ K ∧
      tsupport (fun x =>
        Real.sqrt (quinticProfile ((riemannianEDistOf g p x).toReal / b))) ⊆ K := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hsupp (φ : ℝ → ℝ) (hφ : ∀ r, 2 ≤ r → φ r = 0) :
      tsupport (fun x => φ ((riemannianEDistOf g p x).toReal / b)) ⊆
        riemannianClosedBallOf g p (2 * b) := by
    have h := RicciFlow.Geometry.Metric.distance_profile_tsupport_subset_initial_ball
      (fun _ : ℝ => g) (a := 0) (b := 0) (K := 0) le_rfl le_rfl hb
      (by intro s hs t ht x y; simp) p (φ := φ) (σ := fun _ => 0) hφ
      (fun _ _ => le_rfl) (t := 0) ⟨le_rfl, le_rfl⟩
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul, add_zero] using h
  refine ⟨hg.closedEBall_isCompact p _, ?_, hsupp _ (fun _ => quinticProfile_eq_zero),
    hsupp (fun r => Real.sqrt (quinticProfile r)) (fun r hr => ?_)⟩
  · intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsmall)
  · rw [quinticProfile_eq_zero hr, Real.sqrt_zero]

/-- The explicit counterexample scales give one fixed cutoff radius and a strict
initial support margin. -/
theorem counterexample_cutoff_scale {n A : ℝ} (hn : 1 ≤ n) (hA : 0 < A) :
    10 * A * (1 / (100 * n * A)) = 1 / (10 * n) ∧
      0 < 1 / (10 * n) ∧ 2 * (1 / (10 * n)) = 1 / (5 * n) ∧ 1 / (5 * n) < 1 := by
  have hnpos : 0 < n := by linarith
  refine ⟨?_, by positivity, ?_, ?_⟩
  · field_simp
    norm_num
  · ring
  · apply (div_lt_iff₀ (show 0 < 5 * n by positivity)).mpr
    nlinarith

end RicciFlow.Pseudolocality.Cutoff
