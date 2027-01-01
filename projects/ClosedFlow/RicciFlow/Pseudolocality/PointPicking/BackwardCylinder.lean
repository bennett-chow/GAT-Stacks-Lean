/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistanceVariation
import RicciFlow.Geometry.Curvature.Bounds.RadialControl
import DifferentialGeometry.Geometry.Metric.Distance.ClosedBall

/-!
# The fixed terminal backward cylinder from radial selection

Apply strict scalar first contact separately to each point of the fixed terminal
ball. This retains the selected witnesses and closed spatial/time boundaries,
without a separate compactness argument for a moving first-contact boundary.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.PointPicking
open RicciFlow.Geometry.Flow RicciFlow.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Every fixed terminal-ball point stays strictly inside the selected radial
margin. The stated numerical slack is the only first-contact margin. -/
theorem terminal_ball_distance_lt_radial_margin [NeZero (Module.finrank ℝ E)]
    {g : ℝ → SmoothRiemannianMetric I M} {T Q α A : ℝ}
    (hg : IsRicciFlowOn g (Icc 0 T))
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t))
    (hQ : 0 < Q) (hα : 0 < α) (hQT : α < Q * T) (hA : 1 ≤ A)
    (hmargin : (52 / 5 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
      Real.sqrt (Module.finrank ℝ E : ℝ) * α < 4 * A / 5) (p q : M)
    (hcontrol : ∀ t ∈ Ioc 0 T, ∀ z : M,
      α < t * Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) →
      (riemannianEDistOf (g t) p z).toReal ≤
        (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q)
    (x : M) (hx : x ∈ riemannianClosedBallOf (g T) q (A / (10 * Real.sqrt Q))) :
    ∀ s ∈ Icc (T - α / (2 * Q)) T,
      (riemannianEDistOf (g s) p x).toReal <
        (riemannianEDistOf (g T) p q).toReal + 9 * A / (10 * Real.sqrt Q) := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr hn
  have hApos : 0 < A := by linarith
  have hT : 0 < T := by nlinarith
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hnroot : 1 ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := Real.one_le_sqrt.mpr hn
  let L := α / (2 * Q)
  let C := (104 / 5 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
    Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q
  let B := (4 * A / 5) / Real.sqrt Q
  let f : ℝ → ℝ := fun τ => (riemannianEDistOf (g (T - τ)) p x).toReal
  have hL : 0 < L := by dsimp [L]; positivity
  have hLQ : L * (2 * Q) = α := div_mul_cancel₀ _ (by positivity)
  have hTL : 0 < T - L := by nlinarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbudget : C * L < B := by
    have heq : C * L = ((52 / 5 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
        Real.sqrt (Module.finrank ℝ E : ℝ) * α) / Real.sqrt Q := by
      dsimp [C, L]
      field_simp
      nlinarith [Real.sq_sqrt hQ.le]
    rw [heq]
    exact div_lt_div_of_pos_right hmargin hsqrt
  have hradius : 1 / (10 * Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q) ≤
      A / (10 * Real.sqrt Q) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hprod : 1 ≤ A * Real.sqrt (Module.finrank ℝ E : ℝ) := by nlinarith
    nlinarith
  have hterminal : f 0 ≤ (riemannianEDistOf (g T) p q).toReal + A / (10 * Real.sqrt Q) := by
    have hqx := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ A / (10 * Real.sqrt Q)) hx
    have htri := riemannianEDistOf_toReal_triangle (g T) p q x
      (riemannianEDistOf_ne_top _ p q) (riemannianEDistOf_ne_top _ q x)
    dsimp [f]
    rw [sub_zero]
    linarith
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
  have hsum : A / (10 * Real.sqrt Q) + B + A / (10 * Real.sqrt Q) = A / Real.sqrt Q := by
    dsimp [B]
    ring
  have hd : ∀ τ ∈ Ioo 0 L, f τ ≤ f 0 + B →
      DifferentialGeometry.PDE.RicciFlow.Extinction.Families.UpperRightDiniLE f τ C := by
    intro τ hτ hbarrier
    have ht : T - τ ∈ Icc (T - L) T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have ht0 : 0 < T - τ := hTL.trans_le ht.1
    apply upperRightDiniLE_distance_cylinder S hS
      (show T - τ ∈ D.regular from ⟨ht0, by linarith [hτ.1]⟩)
      (hcomplete _ ⟨ht0.le, ht.2⟩) hQ p x
    intro z hz
    apply RicciFlow.Geometry.Curvature.radial_curvature_bound_on_backward_window
      g hQ hα hQT p q hcontrol ht z
    have hd0 : 0 ≤ (riemannianEDistOf (g T) p q).toReal := ENNReal.toReal_nonneg
    rcases hz with hp | hxz
    · have hp' := (ENNReal.toReal_lt_of_lt_ofReal hp).le.trans hradius
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hR : 0 ≤ A / (10 * Real.sqrt Q) := by positivity
      linarith
    · have hxz' := (ENNReal.toReal_lt_of_lt_ofReal hxz).le.trans hradius
      have htri := riemannianEDistOf_toReal_triangle (g (T - τ)) p x z
        (riemannianEDistOf_ne_top _ p x) (riemannianEDistOf_ne_top _ x z)
      change (riemannianEDistOf (g (T - τ)) p x).toReal ≤ f 0 + B at hbarrier
      linarith
  have hbound := le_linear_of_dini_bound_below_barrier hL.le hC hbudget hc hd
  intro s hs
  have hτ : T - s ∈ Icc 0 L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hbd := hbound (T - s) hτ
  have hCL := mul_le_mul_of_nonneg_left hτ.2 hC
  have hsum' : A / (10 * Real.sqrt Q) + B = 9 * A / (10 * Real.sqrt Q) := by
    dsimp [B]
    ring
  dsimp only [f] at hbd
  rw [sub_sub_cancel, sub_zero] at hbd
  dsimp only [f] at hterminal
  rw [sub_zero] at hterminal
  linarith

/-- The original point-picking cylinder: the spatial set is the closed ball
measured at the terminal time, and both time endpoints remain included. -/
theorem backward_cylinder_curvature_bound
    {g : ℝ → SmoothRiemannianMetric I M} {T Q α A : ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hg : IsRicciFlowOn g (Icc 0 T))
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t))
    (hQ : 0 < Q) (hα : 0 < α)
    (hαsmall : α < 1 / (13 * ((Module.finrank ℝ E : ℝ) - 1) *
      Real.sqrt (Module.finrank ℝ E : ℝ)))
    (hQT : α < Q * T) (hA : 1 ≤ A) (p q : M)
    (hcontrol : ∀ t ∈ Ioc 0 T, ∀ z : M,
      α < t * Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) →
      (riemannianEDistOf (g t) p z).toReal ≤
        (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q →
      Real.sqrt (Tensor0SBundle.normSq0S (g t) z 4 (metricRm04At (g t) z)) ≤ 4 * Q) :
    ∀ x ∈ riemannianClosedBallOf (g T) q (A / (10 * Real.sqrt Q)),
      ∀ t ∈ Icc (T - α / (2 * Q)) T,
        Real.sqrt (Tensor0SBundle.normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ 4 * Q := by
  have hnR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hpred : 0 < (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hsmall := (lt_div_iff₀ (show 0 < 13 * ((Module.finrank ℝ E : ℝ) - 1) *
    Real.sqrt (Module.finrank ℝ E : ℝ) by positivity)).mp hαsmall
  have hmargin : (52 / 5 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
      Real.sqrt (Module.finrank ℝ E : ℝ) * α < 4 * A / 5 := by nlinarith
  intro x hx t ht
  have hd := terminal_ball_distance_lt_radial_margin hg hcomplete hQ hα hQT hA
    hmargin p q hcontrol x hx t ht
  apply RicciFlow.Geometry.Curvature.radial_curvature_bound_on_backward_window
    g hQ hα hQT p q hcontrol ht x
  have hApos : 0 < A := by linarith
  have hR : 0 ≤ A / (10 * Real.sqrt Q) := by positivity
  have heq : 9 * A / (10 * Real.sqrt Q) + A / (10 * Real.sqrt Q) = A / Real.sqrt Q := by ring
  linarith

end RicciFlow.Pseudolocality.PointPicking
