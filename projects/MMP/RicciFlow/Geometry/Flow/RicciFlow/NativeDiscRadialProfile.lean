/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPeakPoint

/-! # A radial scalar test for a complex piece -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Use the squared distance in the ambient chart with the
induced Euclidean metric on a piece of complex dimension j.
The variable p is the squared tangential gradient of that
distance squared. The radius and density constant precede y. -/
def nativeDiscRadialGreen {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (j : ℕ) (A c : ℝ), IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧
    0 < j ∧ 0 < A ∧ 0 < c ∧
    ∀ᶠ y in 𝓝[S] x,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (2 * j) ≤ μ.real (Metric.ball y t)) ∧
      let q := fun z => dist z y ^ 2
      ∃ p : N → ℝ, Measurable p ∧ (∀ᵐ z ∂μ, p z ∈ Icc 0 (4 * q z)) ∧
        ∀ w : N → ℝ, Measurable w → (∀ z, 0 ≤ w z) →
          (∀ z ∈ K, ContDiffAt ℝ ∞ w z ∧ ∀ v, 0 ≤ nativeDiscLevi w z v) →
          ∃ H : N → ℝ, (∀ᵐ z ∂μ, 0 ≤ H z) ∧
            ∀ F : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ ∞ F s) →
              (∀ s, 2 * A ≤ s → F s = 0) →
              (∫ z, w z * (4 * j * deriv F (q z) + p z * deriv (deriv F) (q z)) ∂μ) =
                ∫ z, F (q z) * H z ∂μ

/-- One compact radial primitive for all positive complex
dimensions. Only the absolute upper bound can grow as t shrinks. -/
def nativeDiscRadialProfileContract : Prop :=
  ∀ (j : ℕ) (A : ℝ), 0 < j → 0 < A →
    ∃ D L : ℝ, 0 < D ∧ 0 ≤ L ∧ ∀ t : ℝ, 0 < t → t ^ 2 < A →
      ∃ (F : ℝ → ℝ) (B : ℝ), (∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ ∞ F s) ∧
        (∀ s, 2 * A ≤ s → F s = 0) ∧ (∀ s, 0 ≤ s → F s ≤ 0) ∧
        ∀ s : ℝ, 0 ≤ s → ∀ p ∈ Icc 0 (4 * s),
          let Q := 4 * j * deriv F s + p * deriv (deriv F) s
          |Q| ≤ B ∧ -L ≤ Q ∧ (s < t ^ 2 → D ≤ t ^ (2 * j) * Q)

private def radialGate (A s : ℝ) : ℝ := Real.smoothTransition (2 - s / A)

private lemma radial_gate_smooth (A : ℝ) : ContDiff ℝ ∞ (radialGate A) :=
  Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => 2 - s / A) by fun_prop)

private lemma radial_gate_zero {A s : ℝ} (hA : 0 < A) (hs : 2 * A ≤ s) :
    radialGate A s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((le_div_iff₀ hA).mpr hs)

private def radialTrace (j : ℕ) (A u s p : ℝ) : ℝ :=
  4 * j * (radialGate A s / (s + u) ^ j) + p *
    ((deriv (radialGate A) s * (s + u) ^ j -
      radialGate A s * (j * (s + u) ^ (j - 1))) / ((s + u) ^ j) ^ 2)

private lemma radial_primitive (j : ℕ) (A u : ℝ) (hA : 0 < A) (hu : 0 < u) :
    ∃ F : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ ∞ F s) ∧
      (∀ s, 2 * A ≤ s → F s = 0) ∧ (∀ s, 0 ≤ s → F s ≤ 0) ∧
      ∀ s, 0 ≤ s → ∀ p, 4 * j * deriv F s + p * deriv (deriv F) s =
        radialTrace j A u s p := by
  let g := fun s => radialGate A s / (s + u) ^ j
  let F := fun s => ∫ r in (2 * A)..s, g r
  have hg (s) (hs : s ∈ Ioi (-u)) : ContDiffAt ℝ ∞ g s := by
    have hp : 0 < s + u := by linarith only [show -u < s from hs]
    exact (radial_gate_smooth A).contDiffAt.div
      ((contDiffAt_id.add contDiffAt_const).pow _) (pow_ne_zero _ hp.ne')
  have hmeas : Measurable g := (radial_gate_smooth A).continuous.measurable.div (by fun_prop)
  have hF (s) (hs : s ∈ Ioi (-u)) : HasDerivAt F (g s) s := by
    apply intervalIntegral.integral_hasDerivAt_right _
      hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hg s hs).continuousAt
    apply ContinuousOn.intervalIntegrable
    intro r hr
    exact (hg r ((lt_min (by linarith) hs).trans_le hr.1)).continuousAt.continuousWithinAt
  have hc : ContDiffOn ℝ ∞ F (Ioi (-u)) := by
    refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨fun s hs => (hF s hs).differentiableAt.differentiableWithinAt, ?_⟩
    have hg' : ContDiffOn ℝ ∞ g (Ioi (-u)) := fun s hs => (hg s hs).contDiffWithinAt
    exact hg'.congr fun s hs => (hF s hs).deriv
  have hzero (s) (hs : 2 * A ≤ s) : F s = 0 := by
    unfold F
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro r hr
    rw [uIcc_of_le hs] at hr
    simp only [g, radial_gate_zero hA hr.1, zero_div]
  refine ⟨F, fun s hs => hc.contDiffAt (Ioi_mem_nhds (by linarith)), hzero, ?_, ?_⟩
  · intro s hs
    rcases le_total (2 * A) s with he | he
    · exact (hzero s he).le
    unfold F
    rw [intervalIntegral.integral_symm]
    refine neg_nonpos.mpr (intervalIntegral.integral_nonneg he ?_)
    intro r hr
    exact div_nonneg (Real.smoothTransition.nonneg _) (pow_nonneg (add_nonneg
      (hs.trans hr.1) hu.le) _)
  intro s hs p
  have he : deriv F =ᶠ[𝓝 s] g :=
    (eventually_gt_nhds (show -u < s by linarith)).mono fun r hr => (hF r hr).deriv
  have hden : 0 < s + u := by positivity
  have hnum := ((radial_gate_smooth A).differentiable (by simp) s).hasDerivAt
  have hd := hnum.div (((hasDerivAt_id' s).add_const u).pow j) (pow_ne_zero _ hden.ne')
  rw [he.eq_of_nhds, he.deriv_eq]
  have hd' : deriv g s = (deriv (radialGate A) s * (s + u) ^ j -
      radialGate A s * (j * (s + u) ^ (j - 1))) / ((s + u) ^ j) ^ 2 := by
    simpa only [Pi.pow_apply, mul_one, g] using! hd.deriv
  rw [hd']
  rfl

private lemma radial_box (j : ℕ) (A e f : ℝ) (hA : 0 < A) (he : 0 < e + f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc e A, ∀ s : ℝ, f ≤ s →
      ∀ p ∈ Icc 0 (4 * s), |radialTrace j A u s p| ≤ B := by
  let K := Icc e A ×ˢ Icc f (2 * A) ×ˢ Icc 0 (8 * A)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let Q := fun b : ℝ × ℝ × ℝ => |radialTrace j A b.1 b.2.1 b.2.2|
  have hc : ContinuousOn Q K := by
    intro b hb
    have h : 0 < b.2.1 + b.1 := by linarith only [he, hb.1.1, hb.2.1.1]
    have hd := (radial_gate_smooth A).continuous_deriv (by simp)
    have hg := (radial_gate_smooth A).continuous
    apply ContinuousAt.continuousWithinAt
    unfold Q radialTrace
    fun_prop (disch := positivity)
  obtain ⟨B, hB⟩ := hk.bddAbove_image hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro u hu s hs p hp
  rcases le_or_gt s (2 * A) with hl | hl
  · have hx : (u, s, p) ∈ K :=
      ⟨hu, ⟨hs, hl⟩, hp.1, by linarith only [hp.2, hl]⟩
    exact (hB (mem_image_of_mem Q hx)).trans (le_max_left _ _)
  have hzero : radialGate A =ᶠ[𝓝 s] fun _ => 0 :=
    (eventually_gt_nhds hl).mono fun _ h => radial_gate_zero hA h.le
  simp only [radialTrace, hzero.eq_of_nhds, hzero.deriv_eq, deriv_const', zero_mul, mul_zero,
    zero_div, sub_zero, add_zero, abs_zero]
  exact le_max_right _ _

private lemma radial_inner (j : ℕ) (hj : 0 < j) (A u s p : ℝ) (hu : 0 < u)
    (hA : 0 < A) (hs : 0 ≤ s) (hlt : s < A) (hp : p ≤ 4 * s) :
    4 * j * u / (s + u) ^ (j + 1) ≤ radialTrace j A u s p := by
  have he : radialGate A =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [eventually_lt_nhds hlt] with r hr
    exact Real.smoothTransition.one_of_one_le (by linarith only [(div_lt_one hA).mpr hr])
  have h : 0 < s + u := by positivity
  have hpow : (s + u) ^ (j - 1) = (s + u) ^ j / (s + u) := by
    rw [eq_div_iff h.ne', ← pow_succ, Nat.sub_add_cancel hj]
  unfold radialTrace
  rw [he.eq_of_nhds, he.deriv_eq, deriv_const', hpow, pow_succ]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) j)]

/-- Bound the annulus even at zero regularization. Inside,
the upper bound for the tangential projection leaves exactly
the numerator needed to cancel the density exponent. -/
theorem native_disc_radial_profile : nativeDiscRadialProfileContract := by
  intro j A hj hA
  obtain ⟨L, hL, houter⟩ := radial_box j A 0 A hA (by simpa)
  refine ⟨4 * j / 2 ^ (j + 1), L, by positivity, hL, ?_⟩
  intro t ht ht'
  have hu := sq_pos_of_pos ht
  obtain ⟨F, hc, hz, hn, he⟩ := radial_primitive j A (t ^ 2) hA hu
  obtain ⟨B, _, hb⟩ := radial_box j A (t ^ 2) 0 hA (by simpa)
  refine ⟨F, B, hc, hz, hn, ?_⟩
  intro s hs p hp Q
  have hq : Q = radialTrace j A (t ^ 2) s p := he s hs p
  rw [hq]
  refine ⟨hb _ ⟨le_rfl, ht'.le⟩ _ hs _ hp, ?_, ?_⟩
  · rcases lt_or_ge s A with hl | hl
    · exact (neg_nonpos.mpr hL).trans ((by positivity :
        0 ≤ 4 * (j : ℝ) * t ^ 2 / (s + t ^ 2) ^ (j + 1)).trans
        (radial_inner j hj A _ s p hu hA hs hl hp.2))
    exact (abs_le.mp (houter _ ⟨hu.le, ht'.le⟩ _ hl _ hp)).1
  intro hst
  have hi := radial_inner j hj A _ s p hu hA hs (hst.trans ht') hp.2
  have hb' : 4 * j * t ^ 2 / (2 * t ^ 2) ^ (j + 1) ≤
      4 * j * t ^ 2 / (s + t ^ 2) ^ (j + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [hst]) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb'.trans hi) (pow_nonneg ht.le (2 * j)))
  rw [pow_mul, mul_pow, pow_succ (t ^ 2)]
  field_simp
  exact le_rfl

end DifferentialGeometry.PDE.RicciFlow
end
