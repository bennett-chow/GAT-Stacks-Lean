/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPiece

/-! # Green transfer from the physical metric on each smooth piece -/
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

/-- A finite reference volume on the piece and the ordinary metrics
with the indicated cofactor identities, before any Green tests. -/
def nativeDiscGreenFormTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X]
    (σ : Measure X) (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℝ, N) ∞ S, letI : IsManifold 𝓘(ℝ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  letI : MeasurableSpace S := borel S
  ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, N) S)
    (m : Fin (n + 1) → SmoothRiemannianMetric 𝓘(ℝ, N) S),
  let μ := riemannianVolumeMeasure 𝓘(ℝ, N) S g
  IsFiniteMeasure μ ∧ σ = μ.map Subtype.val ∧
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℝ, N) 𝓘(ℝ, F) ∞ j ∧
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    ∃ R : Fin (n + 1) → S → ℝ, (∀ i, Measurable (R i)) ∧
      let T := fun (i : Fin (n + 1)) (f : Y → ℝ) (x : S) =>
        riemannianVolumeDensity g (m i) x * laplacian (LeviCivita (m i)) (m i) (f ∘ j) x /
          (2 * (n + 1 : ℝ))
      ∀ᵐ x ∂μ,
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

/-- A volume change followed by the compact Green identity in the
same ordinary metric produces the symmetric cofactor tests. -/
def nativeDiscMarkingGreenFormContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (σ : Measure X) (S : Set X)
    (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)) (o : Y) (n : ℕ) (t : ℝ),
    nativeDiscGreenFormTrace h σ S j V o n t → nativeDiscPieceTrace h σ S j V o n t

open DifferentialGeometry.Integral.DivergenceTheorem

section MetricGreen

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {S : Type*} [TopologicalSpace S] [T2Space S] [SigmaCompactSpace S]
  [ChartedSpace N S] [IsManifold 𝓘(ℝ, N) ∞ S]
local notation "IS" => 𝓘(ℝ, N)
private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩

private lemma green_form_swap (m : SmoothRiemannianMetric IS S)
    (u v : S → ℝ) (hu : ContMDiff IS 𝓘(ℝ) ∞ u) (hv : ContMDiff IS 𝓘(ℝ) ∞ v)
    (hc : HasCompactSupport v) :
    let ν := riemannianVolumeMeasure IS S m
    (∫ x, u x * laplacian (LeviCivita m) m v x ∂ν) =
      ∫ x, v x * laplacian (LeviCivita m) m u x ∂ν := by
  intro ν
  let U := ΔG m ⟨u, hu⟩
  let V := ΔG m ⟨v, hv⟩
  have hs : HasCompactSupport V := by
    apply HasCompactSupport.of_support_subset_isCompact (hc : IsCompact (tsupport v))
    intro x hx
    by_contra h
    have he : v =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
    have hz := Δ_g_congr_of_eventuallyEq m hv
      (contMDiff_const : ContMDiff IS 𝓘(ℝ) ∞ (fun _ : S => (0 : ℝ))) he
    exact hx (hz.trans (Δ_g_const m 0 x))
  have hi : Integrable (fun x => u x * V x) ν :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure m
      (hu.continuous.mul (Δ_g_contMDiff m ⟨v, hv⟩).continuous) hs.mul_left
  have hj : Integrable (fun x => v x * U x) ν :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure m
      (hv.continuous.mul (Δ_g_contMDiff m ⟨u, hu⟩).continuous) hc.mul_right
  have h : (∫ x, u x * V x - v x * U x ∂ν) = 0 :=
    green_second_identity_of_hasCompactSupport m hu hv (.inr hc)
  rw [integral_sub hi hj, sub_eq_zero] at h
  simp only [laplacian_levi_eq m hu, laplacian_levi_eq m hv]
  exact h

private lemma green_form_change (g m : SmoothRiemannianMetric IS S) (u v : S → ℝ) (D : ℝ) :
    let μ := riemannianVolumeMeasure IS S g
    let ν := riemannianVolumeMeasure IS S m
    (∫ x, u x * (riemannianVolumeDensity g m x * v x / D) ∂μ) =
      (∫ x, u x * v x ∂ν) / D := by
  intro μ ν
  unfold ν
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g m, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  ring

private lemma green_form_density (g m : SmoothRiemannianMetric IS S)
    (u v : S → ℝ) (hu : ContMDiff IS 𝓘(ℝ) ∞ u) (hv : ContMDiff IS 𝓘(ℝ) ∞ v)
    (hc : HasCompactSupport v) (D : ℝ) :
    let μ := riemannianVolumeMeasure IS S g
    let T := fun (f : S → ℝ) x =>
      riemannianVolumeDensity g m x * laplacian (LeviCivita m) m f x / D
    (∫ x, u x * T v x ∂μ) = ∫ x, v x * T u x ∂μ := by
  intro μ T
  unfold T μ
  rw [green_form_change g m u (laplacian (LeviCivita m) m v) D,
    green_form_change g m v (laplacian (LeviCivita m) m u) D,
    green_form_swap m u v hu hv hc]

end MetricGreen

private lemma green_form_move {Z X : Type*} [MeasurableSpace X]
    (a b : MeasurableSpace Z) (he : a = b) (μ : @Measure Z a) (i : Z → X)
    (hμ : IsFiniteMeasure μ) :
    ∃ ν : @Measure Z b, IsFiniteMeasure ν ∧ (letI := a; μ.map i) = ν.map i ∧
      (∀ f : Z → ℝ, @Measurable Z ℝ a _ f → @Measurable Z ℝ b _ f) ∧
      (∀ f : Z → ℝ, (∫ x, f x ∂ν) = (letI := a; ∫ x, f x ∂μ)) ∧
      ∀ p : Z → Prop, (letI := a; ∀ᵐ x ∂μ, p x) → ∀ᵐ x ∂ν, p x := by
  subst b
  exact ⟨μ, hμ, rfl, fun _ h => h, fun _ => rfl, fun _ h => h⟩

/-- The density used on the piece is relative to its reference
volume. No compactness of the whole piece is needed for the swap. -/
theorem native_disc_marking_greenform : nativeDiscMarkingGreenFormContract := by
  intro F _ _ Y _ _ _ h X _ _ _ _ σ S j k V o n t ht
  obtain ⟨C, H, K, g, m, hμ, he, hj, d, P, hP, hp, hb, R, hR, hf⟩ := ht
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let J : S → Y := j ∘ Subtype.val
  let T := fun (i : Fin (n + 1)) (f : Y → ℝ) (x : S) =>
    riemannianVolumeDensity g (m i) x * laplacian (LeviCivita (m i)) (m i) (f ∘ J) x /
      (2 * (n + 1 : ℝ))
  obtain ⟨ν, hν, hmap, hms, hint, hae⟩ :=
    green_form_move (borel S) (inferInstance : MeasurableSpace S)
      (BorelSpace.measurable_eq (α := ↥S)).symm (riemannianVolumeMeasure 𝓘(ℝ, N) S g)
      Subtype.val hμ
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  refine ⟨ν, hν, he.trans hmap, d, P, hP, hp, hb, T, R, ?_, hae _ hf⟩
  intro i
  refine ⟨hms _ (hR i), ?_, ?_⟩
  · intro f hsm
    have hcont := (contMDiff_laplacian_leviCivita (m i) (hsm.comp hj)).continuous
    apply hms
    exact (((riemannianVolumeDensity_contMDiff g (m i)).continuous.mul hcont).div_const
      (2 * (n + 1 : ℝ))).measurable
  intro f v hsm hv hc
  rw [hint, hint]
  exact green_form_density g (m i) (f ∘ J) (v ∘ J) (hsm.comp hj) (hv.comp hj)
    hc (2 * (n + 1 : ℝ))

end DifferentialGeometry.PDE.RicciFlow
end
