/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingAnnulus

/-! # The radial projective potential on a smooth fiber piece -/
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

open DifferentialGeometry.Geometry

/-- Ambient cutoffs, independent of the singular piece or its volume.
Their transition is at squared projective distance comparable to t². -/
def nativeDiscRadialCutoff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [PreconnectedSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)) : Prop :=
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  ∀ C : ℝ, 0 < C → ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ o : Y, ∃ f : Y → ℝ,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝 o, f z = 1) ∧ (∀ z, t / 2 ≤ dist z o → ∀ᶠ y in 𝓝 z, f y = 0) ∧
      ∀ z, (∀ᶠ y in 𝓝 z, f y = f z) ∨
        (1 - ‖inner ℂ (V o) (V z)‖ ^ 2 ∈ Icc (L * t ^ 2) (M * t ^ 2) ∧
          ∀ d : ℕ, let N := EuclideanSpace ℂ (Fin d)
          ∀ (G : N → Y) (p w : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
            G p = z → pullbackMetricCoefficients h G p w w ≤ C →
            |nativeDiscLevi (f ∘ G) p w| ≤ M / t ^ 2)

/-- The actual Fubini–Study volume and projective data suffice for
the annulus test, given the regular density floor and ambient cutoff. -/
def nativeDiscMarkingRadialContract : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
    ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ s ∈ Icc (0 : ℝ) 1,
    let c := 1 - t ^ 2
    let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
    let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
      s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
    let Q := fderiv ℝ (fderiv ℝ F) z
    let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
    ContDiffAt ℝ ∞ F z ∧
    H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
    (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H) →
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    CanonicalKahlerPotential.IsKahler h → nativeDiscRadialCutoff h V →
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (σ : Measure X) [IsFiniteMeasure σ] (S : Set X) (j : X → Y) (n : ℕ),
      Continuous j → (∀ x y, dist (j x) (j y) = dist x y) →
      nativeDiscReferenceTrace (F := F) σ S j V n →
      (∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * r ^ (2 * (n + 1)) ≤ σ.real (Metric.ball y r)) →
      nativeDiscAnnulusTest h σ j S n

open private height_range from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeight

private lemma radial_ratio {L M r t z P : ℝ} (hL : 0 < L) (hM : 0 < M)
    (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ t) (hr₁ : r ≤ 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P) (he : 1 - z ∈ Icc (L * t ^ 2) (M * t ^ 2)) :
    let δ := 1 - (1 - r ^ 2) * z
    let Q := M + 1 / L + |Real.log L| + |Real.log (M + 1)|
    |(1 / 2 : ℝ) * Real.log δ - Real.log t| ≤ Q ∧
      (δ - (1 - r ^ 2) * P) / δ ^ 2 ≤ 1 / δ ∧ 1 ≤ 1 / δ ∧ 1 / δ ≤ Q / t ^ 2 := by
  intro δ Q
  have hd : 0 < δ := (height_range hr hr₁ hz).1
  have h₀ : L * t ^ 2 ≤ δ := he.1.trans (by
    unfold δ
    linarith only [mul_nonneg (sq_nonneg r) hz.1])
  have h₁ : δ ≤ (M + 1) * t ^ 2 := by
    unfold δ
    linarith only [he.2, (mul_le_of_le_one_right (sq_nonneg r) hz.2).trans
      (pow_le_pow_left₀ hr.le hrt 2)]
  have ht₂ := sq_pos_of_pos ht
  refine ⟨?_, ?_, (one_le_div hd).mpr (height_range hr hr₁ hz).2.2, ?_⟩
  · have hlow := Real.log_le_log hL ((le_div_iff₀ ht₂).mpr h₀)
    have hhigh := Real.log_le_log (div_pos hd ht₂) ((div_le_iff₀ ht₂).mpr h₁)
    rw [Real.log_div hd.ne' ht₂.ne', Real.log_pow, Nat.cast_ofNat] at hlow hhigh
    unfold Q
    have hi := one_div_pos.mpr hL
    exact abs_le.mpr ⟨by
      linarith [neg_le_abs (Real.log L), abs_nonneg (Real.log (M + 1)), abs_nonneg (Real.log L)],
      by
      linarith [le_abs_self (Real.log (M + 1)), abs_nonneg (Real.log L),
        abs_nonneg (Real.log (M + 1))]⟩
  · have hc : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr.le hr₁)
    exact (div_le_div_of_nonneg_right (sub_le_self δ (mul_nonneg hc hP))
      (sq_nonneg _)).trans_eq (by field_simp)
  refine (one_div_le_one_div_of_le (mul_pos hL ht₂) h₀).trans ?_
  rw [show 1 / (L * t ^ 2) = 1 / L / t ^ 2 by ring]
  exact div_le_div_of_nonneg_right
    (by unfold Q; linarith [abs_nonneg (Real.log L), abs_nonneg (Real.log (M + 1))]) ht₂.le

/-- Fix the ball and its cutoff first. Tilt the reference form with
arbitrarily small radii at the same regular center. -/
theorem native_disc_marking_radial : nativeDiscMarkingRadialContract := by
  intro hlev F _ _ _ Y _ _ _ _ _ _ h k V hunit hlocal hh hcut _ _
    X _ _ _ _ σ _ S j n hj hiso href hm
  obtain ⟨c, hc, hmass⟩ := hm
  obtain ⟨hZ, C, hC, _, hpass⟩ := native_disc_marking_comparison h V hunit hlocal
  obtain ⟨hZ', htan⟩ := native_disc_marking_tangent h V hunit hZ
  obtain ⟨B, hB, hdef⟩ := native_disc_marking_rays h V hunit hZ'
  obtain ⟨L, M, hL, hM, htest⟩ := hcut C hC
  let Q := M + 1 / L + |Real.log L| + |Real.log (M + 1)|
  have hMQ : M ≤ Q := by
    unfold Q
    linarith [one_div_pos.mpr hL, abs_nonneg (Real.log L), abs_nonneg (Real.log (M + 1))]
  refine ⟨c, 1 / (1 + B) ^ 2, Q, hc, by positivity, hM.trans_le hMQ, hmass, ?_⟩
  filter_upwards [htest, self_mem_nhdsWithin] with t htest' ht'
  have ht : 0 < t := ht'
  intro a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds a (half_pos ht))] with y hy
  let o := j y
  obtain ⟨f, hf, hfb, hfy, hfo, hfa⟩ := htest' o
  refine ⟨f, hf, fun x => hfb (j x), hj.continuousAt.eventually hfy, ?_, ?_⟩
  · intro x hx
    have hfar : t / 2 ≤ dist (j x) o := by
      rw [show o = j y from rfl, hiso x y]
      linarith only [dist_triangle x y a, Metric.mem_ball.mp hy,
        le_of_not_gt (mt Metric.mem_ball.mpr hx)]
    have hzero := hfo (j x) hfar
    exact ⟨hzero.self_of_nhds, hzero⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr' hr₀ hr₁
  have hr : 0 < r := hr'
  have hrt : r ≤ t := le_of_lt hr₀
  have hr1 : r ≤ 1 := le_of_lt hr₁
  have h₀ := native_disc_marking_reference hlev V hunit hlocal σ S j n href o r hr hr1
  have h₁ := native_disc_marking_quadratic (F := F) σ S j V o n r h₀
  have h₂ := native_disc_marking_ambienttrace h σ S j V o n r hh h₁
  have h₃ := native_disc_marking_cofactor h σ S j V o n r h₂
  have h₄ := native_disc_marking_greenform h σ S j V o n r h₃
  have h₅ := native_disc_marking_piece h V hunit hlocal σ S j hj o n r hr hr1 h₄
  have h₆ := native_disc_marking_section h V hunit hlocal σ j o n r h₅
  have h₇ := native_disc_marking_cutoffs h σ j V o n r h₆
  have h₈ := native_disc_marking_squares h V hunit hlocal σ j o n r hr hr1 h₇
  have h₉ := native_disc_marking_boundary h σ j V o n r h₈
  have hproj := native_disc_marking_polarization h σ j V o n r hunit hr hr1 h₉
  obtain ⟨P, htrace⟩ := htan σ j o n C r (hpass σ j o n r hproj)
  obtain ⟨hs, hξ, hh₁, hheight⟩ := hdef o
  have hheight' := hheight σ j n C r P htrace
  let ξ := fun z => ‖inner ℂ (V o) (V z)‖ ^ 2
  obtain ⟨hℓ, _, hdiag, hfloor⟩ :=
    native_disc_marking_height hlev h σ j ξ n C r P hr hr1 hs hξ hheight'
  have hball : ∀ᵐ x ∂σ.restrict (Metric.ball y r), 1 - ξ (j x) ≤ B * r ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hdist : dist (j x) o ≤ r := (hiso x y).trans_le (Metric.mem_ball.mp hx).le
    exact (hh₁ (j x)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg hdist 2) hB)
  have hP : ∀ᵐ x ∂σ, 0 ≤ P x := by
    obtain ⟨_, _, _, he⟩ := hheight'
    filter_upwards [he] with x hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := hx
    rw [heq]
    exact sq_nonneg _
  refine ⟨_, _, _, C, Real.log t, hℓ, hdiag, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (hfloor _ B hB hball), hP]
    with x hx hp
  refine ⟨hx, ?_⟩
  rcases hfa (j x) with hconst | ⟨hann, hb⟩
  · exact Or.inl hconst
  obtain ⟨hlog, hu, hv, hA⟩ := radial_ratio hL hM ht hr hrt hr1 (hξ (j x)) hp hann
  refine Or.inr ⟨hlog, hu, hv, hA, ?_⟩
  intro d _ G p w hG he hh'
  exact (hb d G p w hG he hh').trans (div_le_div_of_nonneg_right hMQ (sq_nonneg _))

end DifferentialGeometry.PDE.RicciFlow
end
