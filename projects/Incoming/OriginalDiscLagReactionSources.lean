/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLagReaction
import OriginalDiscLagTraceSources

/-! # Bounded horizontal trace through the incoming time -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- The trace bound is independent of the proper truncation.
Growth at the deleted end and its integral cost can depend on b. -/
def nativeDiscHorizontalBoundContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (h : SmoothRiemannianMetric II M) (R : M → ℝ) (B χ : Form E M 2)
    (T p a r V K : ℝ) (f v : ℝ → C^∞⟮II, M; ℝ⟯) (Q : ℝ → M → ℝ),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let Z := fun t x => Real.log (1 + Q t x)
    0 < p → p < a → a < T → 0 < r →
    nativeDiscAffineClockPath h f g R B χ T → nativeAffinePotentialPath S p T f v →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ B x e ∧ 0 ≤ B x e + T * χ x e) →
    (∀ x, ∃ F : C^∞⟮II, M; ℝ⟯,
      (∀ u : TangentSpace II x, let e := ![u, J x u]
        r * manifoldDdc J F F.contMDiff x e ≤ B x e + T * χ x e) ∧
      ∀ t ∈ Ioo p T, 4 * Q t x = laplacian (LeviCivita (g t)) (g t) F x) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun z : ℝ × M => Z z.1 z.2) (Ioo p T ×ˢ univ) →
    (∀ t ∈ Ico a T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧ Continuous (Q t) ∧
      ∀ x, -K ≤ S.scalar t x ∧ 0 ≤ Q t x ∧
        deriv (fun u => Z u x) t - laplacian (LeviCivita (g t)) (g t) (Z t) x ≤ 8 * Q t x) →
    (∀ b ∈ Ioo a T, ∃ (L : C^∞⟮II, M; ℝ⟯) (H N : ℝ), 0 ≤ H ∧ 0 ≤ N ∧
      exceptionalSlabBounds S a (b - a) L ∧
      ∀ t ∈ Icc a b, ∀ x, Q t x ≤ H * Real.exp (N * L x)) →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo a T, ∀ x, (t - a) * (1 + Q t x) ≤ C

/-- First fix the reaction and the final constant. To estimate
at b, use the exceptional test on [a,b] with its own moment cap. -/
theorem native_disc_horizontal_bound {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscHorizontalBoundContract S := by
  intro hS h R B χ T p a r V K f v Q g μ Z hp hpa ha hr path hv hg hsign hchart hz hdata hgr
  let W := fun t => (T - t) • v t + f t
  have ha₀ := hp.trans hpa
  have hT := ha₀.trans ha
  obtain ⟨hw, U, hU, hu⟩ := native_disc_lag_margin S hS h R B χ T p a r f v Q
    hp hpa ha hr path hv hsign hchart
  obtain ⟨A, C, lam, Y, hA, hC, hlam, hY, he, hP⟩ :=
    native_disc_lag_reaction S p a T r U W Q hpa hr hU.le hw hz (by
      intro t ht x
      obtain ⟨_, hq, hl⟩ := (hdata t ht).2.2.2 x
      exact ⟨(hu t ht x).2.1, hq, hl, (hu t ht x).2.2.2⟩)
  let cap := fun b => max (Real.exp 1 * (b - a)) ((1 + C * (b - a)) / lam)
  have hcap (b) (hab : a < b) : 0 < cap b :=
    (mul_pos (Real.exp_pos 1) (sub_pos.mpr hab)).trans_le (le_max_left _ _)
  refine ⟨cap T, hcap T ha, ?_⟩
  intro b hb x
  have hj : Icc a b ⊆ Ico a T := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hj' : Icc a b ⊆ Ioo p T := fun _ ht => ⟨hpa.trans_le ht.1, (hj ht).2⟩
  obtain ⟨L, H, N, hH, hN, hL, hgrow⟩ := hgr b hb
  let c := a / T * r
  have hc : 0 < c := mul_pos (div_pos ha₀ hT) hr
  obtain ⟨_, hm⟩ := native_disc_schwarz_moment h f g R B χ T path hg Q a b c (3 * U) V
    ha₀ hb.1.le hb.2 hc (by positivity) (by
      intro t ht
      obtain ⟨hμ, hV, hq, hx⟩ := hdata t (hj ht)
      refine ⟨hμ, hV, hq, ?_⟩
      intro y
      obtain ⟨hu₀, _, hδ, _⟩ := hu t (hj ht) y
      have hn := (hx y).2.1
      refine ⟨hu₀.trans (by linarith only [hU]), hn, ?_⟩
      have ht' := ha₀.trans_le ht.1
      have hk : (1 - t / T) * c ≤ t / T * r := calc
        _ ≤ c := mul_le_of_le_one_left hc.le (sub_le_self _ (div_pos ht' hT).le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht.1 hT.le) hr.le
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (by positivity))) hδ)
  let M₃ := SchwarzPotential.momentConstant A (3 * U) V
    (2 * (Module.finrank ℝ E : ℝ) * V / (4 * (1 - b / T) * c))
  let P := Real.log (1 + H) + N + 2 * A * U + 1
  have hP₀ : 0 ≤ P := by
    have hl := Real.log_nonneg (show 1 ≤ 1 + H by linarith only [hH])
    unfold P
    positivity
  have hcomp := native_disc_absorption S hS (Ioo p T) a b K P C lam M₃ isOpen_Ioo
    hv.1 hb.1 hj' hP₀ hC hlam (fun t ht y => ((hdata t (hj ht)).2.2.2 y).1) L hL Y hY (by
      intro t ht y
      refine ⟨(hP t (hj ht) y).1, ?_⟩
      rw [he t (hj' ht)]
      exact SchwarzPotential.log_energy_growth ((hdata t (hj ht)).2.2.2 y).2.1 hH hN
        (hL.1 y) hA.le hU.le (hu t (hj ht) y).2.1 (hgrow t ht y))
    (fun t ht y => (hP t (hj ht) y).2) (by
      intro t ht
      obtain ⟨hi, hb₁⟩ := (hm t ht).2.2 A hA.le
      have hm' : Continuous (Y t) := (Y t).contMDiff.continuous
      have hl (y) : 0 ≤ Y t y := zero_le_one.trans (hP t (hj ht) y).1
      have hle (y) : Y t y ^ 3 ≤ (Z t y - A * f t y + (1 + A * (3 * U))) ^ 3 := by
        apply pow_le_pow_left₀ (hl y)
        have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hu t (hj ht) y).1).2 hA.le
        have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hu t (hj ht) y).2.1).1 hA.le
        rw [he t (hj' ht)]
        unfold Z
        linarith only [h₁, h₂]
      have hi' : Integrable (fun y => Y t y ^ 3) (μ t) :=
        hi.mono' (hm'.pow 3).aestronglyMeasurable (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hl y) _)]
          exact hle y)
      exact ⟨hi', (integral_mono hi' hi hle).trans hb₁⟩)
  have hb₀ := (right_mem_Icc.mpr hb.1.le)
  have hs : Y b x ≤ Real.log (cap b / (b - a)) := hcomp b ⟨hb.1, le_rfl⟩ x
  rw [he b (hj' hb₀)] at hs
  have hz' : Real.log (1 + Q b x) ≤ Real.log (cap b / (b - a)) := by
    have hm' := mul_le_mul_of_nonneg_left (abs_le.mp (hu b (hj hb₀) x).2.1).2 hA.le
    linarith only [hs, hm']
  have hh := Real.exp_le_exp.mpr hz'
  have hq := ((hdata b (hj hb₀)).2.2.2 x).2.1
  rw [Real.exp_log (by positivity : 0 < 1 + Q b x),
    Real.exp_log (div_pos (hcap b hb.1) (sub_pos.mpr hb.1))] at hh
  apply ((le_div_iff₀' (sub_pos.mpr hb.1)).mp hh).trans
  have hl := sub_le_sub_right hb.2.le a
  exact max_le_max (mul_le_mul_of_nonneg_left hl (Real.exp_pos 1).le)
    (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hC)) hlam.le)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_horizontal_bound))

end DifferentialGeometry.PDE.RicciFlow
end
