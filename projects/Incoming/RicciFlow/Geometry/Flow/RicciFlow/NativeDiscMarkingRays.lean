/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeight

/-! # Uniform quadratic height bounds on projective rays -/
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

/-- Lift data over a single projective map. Unit representatives
need no continuity, and local holomorphic lifts may change phase. -/
def nativeDiscRayTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (C t : ℝ) (P : X → ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  let b := fun x => (δ x - c * P x) / δ x ^ 2
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
        (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
    ∀ᵐ x ∂σ, ∃ d : ℕ,
      let N := EuclideanSpace ℂ (Fin d)
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (G : N → Y) (p : N) (v : Fin (n + 1) → N) (Z : N → A),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun l => pullbackMetricCoefficients h G p (v l) (v l)
        let L := fun (f : Y → ℝ) l => nativeDiscLevi (f ∘ G) p (v l)
        (∀ l, H l ≤ C) ∧ ContDiffAt ℂ 2 Z p ∧ ‖Z p‖ = 1 ∧
        (∀ᶠ y in 𝓝 p, ∃ r : ℂ, V (G y) = r • Z y) ∧
        let D := fun i => fderiv ℂ Z p (v i)
        (∀ l, ‖D l‖ = 1 ∧ inner ℂ (Z p) (D l) = 0) ∧
        P x = ‖inner ℂ (D 0) w‖ ^ 2 ∧ (∀ l : Fin n, inner ℂ (D l.succ) w = 0) ∧
        ∀ i : Fin (n + 1),
          let z := a x ^ i.val / (n + 1 : ℝ)
          let w := ((n : ℝ) - i.val + i.val * (b x / a x)) * z / n
          R i x = z * H 0 + w * (∑ l : Fin n, H l.succ) ∧
          ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
            T i f x = z * L f 0 + w * (∑ l : Fin n, L f l.succ)

/-- A single uniform bound on the quadratic height deficit for
all anchors, together with the height trace on every piece. -/
def nativeDiscMarkingRaysContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, ∃ Z : Y → EuclideanSpace ℂ (Fin k),
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℂ (Fin k)) ∞ Z y ∧
      (∀ᶠ x in 𝓝 y, ∃ r : ℂ, V x = r • Z x)) →
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∃ B : ℝ, 0 ≤ B ∧ ∀ o : Y,
      let ξ := fun y => ‖inner ℂ (V o) (V y)‖ ^ 2
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ξ ∧ (∀ y, ξ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, 1 - ξ y ≤ B * dist y o ^ 2) ∧
      ∀ {X : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y)
        (n : ℕ) (C t : ℝ) (P : X → ℝ),
        nativeDiscRayTrace h σ j V o n C t P → nativeDiscHeightTrace h σ j ξ n C t P

open InnerProductSpace

section Rays

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

private def rayOperator (z : A) : A →L[ℝ] A :=
  (rankOne ℂ z z).restrictScalars ℝ

private lemma ray_apply (z w : A) : rayOperator z w = inner ℂ z w • z := rfl

private lemma ray_smooth [FiniteDimensional ℂ A] :
    ContDiff ℝ ∞ (rayOperator (A := A)) := by
  rw [contDiff_clm_apply_iff]
  intro u
  exact (contDiff_id.inner ℂ contDiff_const).smul contDiff_id

private lemma ray_factor {z v : A} {r : ℂ} (hv : ‖v‖ = 1) (he : v = r • z) :
    ‖z‖ ^ 2 ≠ 0 ∧ ‖r‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
  rw [he, norm_smul] at hv
  have e : ‖r‖ ^ 2 * ‖z‖ ^ 2 = 1 := by rw [← mul_pow, hv, one_pow]
  exact ⟨right_ne_zero_of_mul_eq_one e, eq_inv_of_mul_eq_one_left e⟩

private lemma ray_rescale {z v : A} {r : ℂ} (hv : ‖v‖ = 1) (he : v = r • z) :
    rayOperator v = (‖z‖ ^ 2)⁻¹ • rayOperator z := by
  rw [← (ray_factor hv he).2, he]
  ext w
  rw [_root_.smul_apply, ray_apply, ray_apply, inner_smul_left, smul_smul,
    ← Complex.coe_smul, Complex.ofReal_pow, ← Complex.conj_mul', smul_smul]
  ring_nf

private lemma ray_formula (w : A) {z v : A} {r : ℂ} (hv : ‖v‖ = 1) (he : v = r • z) :
    ‖inner ℂ w v‖ ^ 2 = ‖inner ℂ w z‖ ^ 2 / ‖z‖ ^ 2 := by
  rw [he, inner_smul_right, norm_mul, mul_pow, (ray_factor hv he).2, div_eq_mul_inv, mul_comm]

private lemma ray_deficit (v w : A) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 - ‖inner ℂ w v‖ ^ 2 = ‖(rayOperator w - rayOperator v) w‖ ^ 2 := by
  have hs : rayOperator w w = w := by
    simp [ray_apply, inner_self_eq_norm_sq_to_K, hw]
  have hperp : inner ℂ (rayOperator v w) (w - rayOperator v w) = 0 := by
    rw [ray_apply, inner_smul_left, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [hv]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
  simp only [add_sub_cancel, hw, ray_apply, norm_smul, hv, mul_one, norm_inner_symm v w] at he
  rw [_root_.sub_apply, hs, ray_apply]
  linarith only [he]

end Rays

open private weight_lip from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingWeights

/-- Smooth rank-one projectors give a single Lipschitz constant.
The squared norm of the orthogonal remainder is the height deficit. -/
theorem native_disc_marking_rays : nativeDiscMarkingRaysContract := by
  intro F _ _ _ Y _ _ _ _ _ _ h k V hV hZ _ _
  let A := EuclideanSpace ℂ (Fin k)
  let U := fun y => rayOperator (V y)
  have hU : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A →L[ℝ] A) ∞ U := by
    intro y
    obtain ⟨Z, hsm, he⟩ := hZ y
    obtain ⟨r, hr⟩ := he.self_of_nhds
    have hp := (ray_factor (hV y) hr).1
    have hn : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun x => ‖Z x‖ ^ 2) y :=
      (contDiff_norm_sq ℂ).contDiffAt.contMDiffAt.comp y hsm
    refine ((hn.inv₀ hp).smul
      (ray_smooth.contDiffAt.contMDiffAt.comp y hsm)).congr_of_eventuallyEq ?_
    filter_upwards [he] with x hx
    obtain ⟨s, hs⟩ := hx
    exact ray_rescale (hV x) hs
  obtain ⟨J, hJ, hdist⟩ := weight_lip h U hU
  refine ⟨J ^ 2, sq_nonneg _, ?_⟩
  intro o ξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : ξ = fun y => ‖U y (V o)‖ ^ 2 := by
      funext y
      rw [show U y (V o) = _ from ray_apply (V y) (V o), norm_smul, hV, mul_one,
        norm_inner_symm (V y) (V o)]
    rw [he]
    exact (contDiff_norm_sq ℂ).contMDiff.comp
      ((ContinuousLinearMap.apply ℝ A (V o)).contDiff.contMDiff.comp hU)
  · intro y
    have hn := norm_inner_le_norm (𝕜 := ℂ) (V o) (V y)
    rw [hV, hV, mul_one] at hn
    exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) hn⟩
  · intro y
    have he := (U o - U y).le_opNorm (V o)
    rw [hV, mul_one, ← dist_eq_norm, dist_comm] at he
    unfold ξ
    rw [ray_deficit _ _ (hV y) (hV o), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he.trans (hdist y o)) _
  intro X _ σ j n C t P htrace
  obtain ⟨T, R, htr, hae⟩ := htrace
  refine ⟨T, R, htr, ?_⟩
  filter_upwards [hae] with x hx
  obtain ⟨d, G, p, v, Z, hG, heq, hH, hz, hn, he, hv, hP, horth, hrep⟩ := hx
  refine ⟨d, k, G, p, v, Z, V o, hG, heq, hH, hz, hn, hV o, ?_, hv, hP, horth, hrep⟩
  filter_upwards [he] with y hy
  obtain ⟨s, hs⟩ := hy
  exact ray_formula (V o) (hV _) hs

end DifferentialGeometry.PDE.RicciFlow
end
