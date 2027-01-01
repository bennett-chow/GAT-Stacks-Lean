/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPolarization

/-! # Removal of the boundary in pure metric tests -/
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

/-- On each piece only require the Green identity against tests
localized by smooth cutoffs. The trace has a positive square form
and the lower error of the cutoff trace tends to zero. -/
def nativeDiscBoundaryTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      (∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ) ∧
      (∀ᵐ x ∂σ, T i (fun _ => 1) x = 0 ∧
        ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
          ∀ r : ℝ, 0 < r →
            r * |T i (fun y => f y * g y) x - f (j x) * T i g x - g (j x) * T i f x| ≤
              (T i (fun y => f y * f y) x - 2 * (f (j x) * T i f x)) +
              r ^ 2 * (T i (fun y => g y * g y) x - 2 * (g (j x) * T i g x))) ∧
      ∃ (χ : ℕ → Y → ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧
        (∀ᵐ x ∂σ, Tendsto (fun m => χ m (j x)) atTop (𝓝 1)) ∧
        ∀ m, b m ∈ Ioc 0 1 ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (χ m) ∧
          (∀ᵐ x ∂σ, χ m (j x) ∈ Icc 0 1 ∧ -(b m) ^ 2 ≤ T i (χ m) x) ∧
          ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
            (∫ x, f (j x) * T i (fun y => χ m y * g y) x ∂σ) =
              ∫ x, χ m (j x) * g (j x) * T i f x ∂σ) ∧
    ∀ᵐ x ∂σ,
      let N := EuclideanSpace ℂ (Fin (n + 1))
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun v => pullbackMetricCoefficients h G p v v
        let L := fun (f : Y → ℝ) v => nativeDiscLevi (f ∘ G) p v
        Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p) ∧
        ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
          (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
          let D := fderiv ℂ Z p
          ∀ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) →
            (∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) →
            let b := (δ x - c * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ x ^ 2
            ∀ i : Fin (n + 1),
              let z := (1 + i.val * a x) ^ n / (n + 1 : ℝ)
              let w := (1 + i.val * b) / (1 + i.val * a x) * z
              R i x = z * H (v 0) + w * (∑ l : Fin n, H (v l.succ)) ∧
              ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
                T i f x = z * L f (v 0) + w * (∑ l : Fin n, L f (v l.succ))

/-- Recover symmetry for unrestricted smooth tests on the compact
resolution, leaving the pointwise cofactor formulas unchanged. -/
def nativeDiscMarkingBoundaryContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (j : X → Y) {k : ℕ}
    (V : Y → EuclideanSpace ℂ (Fin k)) (o : Y) (n : ℕ) (t : ℝ),
    nativeDiscBoundaryTrace h σ j V o n t → nativeDiscPureTrace h σ j V o n t

private lemma boundary_point {f g χ u v w z e r M : ℝ}
    (hr : r ∈ Ioc 0 1) (hf : |f| ≤ M) (hg : |g| ≤ M) (hc : χ ∈ Icc 0 1)
    (hw : -r ^ 2 ≤ w)
    (he : r * |u - χ * v - g * w| ≤ z - 2 * (χ * w) + r ^ 2 * e) :
    ‖r * (f * u - χ * f * v)‖ ≤
      M * (z + M * w + r ^ 2 * (e + 2 + 2 * M)) := by
  have hM := (abs_nonneg _).trans hf
  have hc' : -r ^ 2 ≤ χ * w := by
    nlinarith [mul_nonneg hc.1 (show 0 ≤ w + r ^ 2 by linarith),
      mul_le_of_le_one_left (sq_nonneg r) hc.2]
  have hw' : |w| ≤ w + 2 * r ^ 2 := abs_le.mpr ⟨by linarith, by linarith [sq_nonneg r]⟩
  have ha : r * |g * w| ≤ M * (w + 2 * r ^ 2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hr.2).trans
      (mul_le_mul hg hw' (abs_nonneg _) hM)
  have hb : r * |u - χ * v| ≤ z + M * w + r ^ 2 * (e + 2 + 2 * M) := by
    have ht : |u - χ * v| ≤ |u - χ * v - g * w| + |g * w| := by
      simpa using abs_add_le (u - χ * v - g * w) (g * w)
    have hd := mul_le_mul_of_nonneg_left ht hr.1.le
    linarith
  rw [show r * (f * u - χ * f * v) = f * (r * (u - χ * v)) by ring,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr.1]
  exact mul_le_mul hf hb (mul_nonneg hr.1.le (abs_nonneg _)) hM

private lemma boundary_integrated {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {d z w B : X → ℝ} {r M : ℝ} (hr : 0 < r)
    (hz : Integrable z σ) (hw : Integrable w σ) (hB : Integrable B σ)
    (hz' : ∫ x, z x ∂σ = 0) (hw' : ∫ x, w x ∂σ = 0)
    (he : ∀ᵐ x ∂σ, ‖r * d x‖ ≤ M * (z x + M * w x + r ^ 2 * B x)) :
    ‖∫ x, d x ∂σ‖ ≤ r * (M * ∫ x, B x ∂σ) := by
  have h := norm_integral_le_of_norm_le
    (((hz.add (hw.const_mul M)).add (hB.const_mul (r ^ 2))).const_mul M) he
  rw [integral_const_mul, norm_mul, Real.norm_eq_abs r, abs_of_pos hr,
    integral_const_mul, integral_add' (hz.add (hw.const_mul M)) (hB.const_mul (r ^ 2)),
    integral_add' hz (hw.const_mul M), integral_const_mul, integral_const_mul, hz', hw'] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hr

private lemma boundary_limit {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {D : X → ℝ} {A : ℕ → X → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (hD : Integrable D σ) (hA : ∀ m, Integrable (fun x => A m x * D x) σ)
    (hc : ∀ m, ∀ᵐ x ∂σ, A m x ∈ Icc 0 1)
    (hl : ∀ᵐ x ∂σ, Tendsto (fun m => A m x) atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ m, ‖∫ x, A m x * D x ∂σ‖ ≤ b m * C) : ∫ x, D x ∂σ = 0 := by
  have ht : Tendsto (fun m => ∫ x, A m x * D x ∂σ) atTop (𝓝 (∫ x, D x ∂σ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun m => (hA m).aestronglyMeasurable) hD.norm
    · intro m
      filter_upwards [hc m] with x hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2
    filter_upwards [hl] with x hx
    simpa using hx.mul_const (D x)
  have h := le_of_tendsto_of_tendsto ht.norm (hb.mul_const C) (Eventually.of_forall he)
  rw [zero_mul, norm_le_zero_iff] at h
  exact h

/-- At a fixed parameter the one-sided lower error suffices for
Green symmetry. No bound uniform in the concentrating metric is needed. -/
theorem native_disc_marking_boundary : nativeDiscMarkingBoundaryContract := by
  intro F _ _ Y _ _ _ _ h X _ σ _ j k V o n t hp
  obtain ⟨T, R, htest, hpiece⟩ := hp
  refine ⟨T, R, ?_, hpiece⟩
  intro i
  obtain ⟨hR, hI, hsq, χ, b, hb, hl, hχ⟩ := htest i
  refine ⟨hR, ?_⟩
  intro f g hf hg
  have hfg := hI f g hf hg
  have hgf := hI g f hg hf
  refine ⟨hfg, hgf, ?_⟩
  have h₁ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun _ : Y => (1 : ℝ)) := contMDiff_const
  have hint : ∀ u : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ u → Integrable (T i u) σ := by
    intro u hu
    simpa only [one_mul] using hI _ u h₁ hu
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  let M := max a c
  let B := fun x => (T i (fun y => g y * g y) x - 2 * (g (j x) * T i g x)) + 2 + 2 * M
  have hB : Integrable B σ :=
    (((hint _ (hg.mul hg)).sub ((hI g g hg hg).const_mul 2)).add
      (integrable_const _)).add (integrable_const _)
  let D := fun x => g (j x) * T i f x - f (j x) * T i g x
  let A := fun m x => χ m (j x)
  have hD : Integrable D σ := hgf.sub hfg
  have hd (m : ℕ) (x : X) : A m x * D x =
      χ m (j x) * g (j x) * T i f x - χ m (j x) * f (j x) * T i g x := by
    unfold D A
    ring
  have hA (m : ℕ) : Integrable (fun x => A m x * D x) σ := by
    simp_rw [hd]
    have hs := (hχ m).2.1
    exact (hI _ _ (hs.mul hg) hf).sub (hI _ _ (hs.mul hf) hg)
  apply Eq.symm
  rw [← sub_eq_zero, ← integral_sub hgf hfg]
  refine boundary_limit (A := A) (D := D) (C := M * ∫ x, B x ∂σ) hD hA
    (fun m => (hχ m).2.2.1.mono fun _ hx => hx.1) hl hb ?_
  intro m
  obtain ⟨hr, hs, hcut, hgreen⟩ := hχ m
  have hzero (u : Y → ℝ) (hu : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ u) :
      (∫ x, T i (fun y => χ m y * u y) x ∂σ) = 0 := by
    have ht := hgreen _ _ h₁ hu
    simp only [one_mul] at ht
    refine ht.trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [hsq] with x hx
    rw [hx.1, mul_zero, Pi.zero_apply]
  have hz : (∫ x, T i (χ m) x ∂σ) = 0 := by simpa only [mul_one] using hzero _ h₁
  simp_rw [hd]
  have hi₁ := hI (fun y => χ m y * g y) f (hs.mul hg) hf
  have hi₂ := hI (fun y => χ m y * f y) g (hs.mul hf) hg
  have hi₃ := hI f (fun y => χ m y * g y) hf (hs.mul hg)
  rw [integral_sub hi₁ hi₂, ← hgreen f g hf hg, ← integral_sub hi₃ hi₂]
  refine boundary_integrated hr.1 (hint _ (hs.mul hs)) (hint _ hs) hB (hzero _ hs) hz ?_
  filter_upwards [hcut, hsq] with x hx hx'
  have hfx : |f (j x)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (ha _ (mem_univ _)).trans (le_max_left _ _)
  have hgx : |g (j x)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hc _ (mem_univ _)).trans (le_max_right _ _)
  exact boundary_point hr hfx hgx hx.1 hx.2 (hx'.2 _ _ hs hg _ hr.1)

end DifferentialGeometry.PDE.RicciFlow
end
