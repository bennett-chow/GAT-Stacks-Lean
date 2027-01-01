/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingUnion

/-! # Mass and reference cost by finite mixed powers -/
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

/-- Successive mixed powers in one chart at almost every point.
Only pointwise comparison of each reference trace to the preceding
density is required. There is no assumed uniform integral bound. -/
def nativeDiscMixedPowers {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (ℓ : Y → ℝ) (n : ℕ) (C : ℝ) (k : X → ℝ) : Prop :=
  ∃ (T : Fin n → (Y → ℝ) → X → ℝ) (R : Fin n → X → ℝ) (K : ℕ → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
        (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
    (∀ᵐ x ∂σ, ∃ d m : ℕ, let N := EuclideanSpace ℂ (Fin d)
      ∃ (G : N → Y) (p : N) (v : Fin n → Fin m → N),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        ∀ i, R i x = (∑ l, pullbackMetricCoefficients h G p (v i l) (v i l)) ∧
          ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
            T i f x = ∑ l, nativeDiscLevi (f ∘ G) p (v i l)) ∧
    (∀ᵐ x ∂σ, K 0 x = 1 ∧ K n x = k x ∧
      ∀ i : Fin n, K (i.val + 1) x = K i.val x + T i ℓ x ∧ R i x ≤ C * K i.val x)

/-- Telescope the densities and recover the integrated reference
budget from the original volume, uniformly in the concentration scale. -/
def nativeDiscMarkingPowersContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (j : X → Y) (ℓ : Y → ℝ) (n : ℕ) (C : ℝ) (k : X → ℝ),
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ → nativeDiscMixedPowers h σ j ℓ n C k →
    ∃ (T : (Y → ℝ) → X → ℝ) (R : X → ℝ), nativeDiscSymmetricTrace h σ j T R ∧
      (∀ᵐ x ∂σ, 1 + T ℓ x = k x) ∧
      (∫ x, R x ∂σ) ≤ n * (C * σ.real univ) ∧ Integrable k σ ∧ (∫ x, k x ∂σ) = σ.real univ

open private polar_mean from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPolar

private lemma mixed_mass {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
    {n : ℕ} (L : Fin n → X → ℝ) (K : ℕ → X → ℝ)
    (hL : ∀ i, Integrable (L i) σ ∧ (∫ x, L i x ∂σ) = 0)
    (he : ∀ᵐ x ∂σ, K 0 x = 1 ∧ ∀ i : Fin n, K (i.val + 1) x = K i.val x + L i x) :
    ∀ l ≤ n, Integrable (K l) σ ∧ (∫ x, K l x ∂σ) = σ.real univ := by
  intro l hl
  induction l with
  | zero =>
    have h₀ : K 0 =ᵐ[σ] fun _ => 1 := he.mono fun _ hx => hx.1
    exact ⟨(integrable_const _).congr h₀.symm,
      (integral_congr_ae h₀).trans (by simp [Measure.real])⟩
  | succ l ih =>
    let i : Fin n := ⟨l, hl⟩
    obtain ⟨hi, hm⟩ := ih (Nat.le_of_succ_le hl)
    have hs : K (l + 1) =ᵐ[σ] fun x => K l x + L i x := he.mono fun _ hx => hx.2 i
    refine ⟨(hi.add (hL i).1).congr hs.symm, ?_⟩
    rw [integral_congr_ae hs, integral_add hi (hL i).1, hm, (hL i).2, add_zero]

private lemma mixed_endpoint {n : ℕ} (K : ℕ → ℝ) (v : Fin n → ℝ) (h₀ : K 0 = 1)
    (he : ∀ i : Fin n, K (i.val + 1) = K i.val + v i) :
    1 + ∑ i, v i = K n := by
  have hs : (∑ i, v i) = ∑ i : Fin n, (K (i.val + 1) - K i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i, add_sub_cancel_left]
  rw [hs, Fin.sum_univ_eq_sum_range (fun i => K (i + 1) - K i),
    Finset.sum_range_sub, h₀, add_sub_cancel]

private lemma mixed_concat {N : Type*} {n m : ℕ} (v : Fin n → Fin m → N) (f : N → ℝ) :
    (∑ i, ∑ l, f (v i l)) =
      ∑ l : Fin (n * m), f (v (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2) := by
  simpa only [Fintype.sum_prod_type] using
    (finProdFinEquiv.symm.sum_comp (fun z : Fin n × Fin m => f (v z.1 z.2))).symm

/-- Add all trace operators in their common germ, then use the
zero integral of each increment to retain the original total mass. -/
theorem native_disc_marking_powers : nativeDiscMarkingPowersContract := by
  intro F _ _ _ Y _ _ _ h X _ σ _ j ℓ n C k hl hm
  obtain ⟨T, R, K, hs, hp, he⟩ := hm
  have htrace (i : Fin n) : nativeDiscSymmetricTrace h σ j (T i) (R i) := by
    refine ⟨(hs i).1, ?_, (hs i).2⟩
    filter_upwards [hp] with x hx
    obtain ⟨d, m, G, p, v, hG, hv, ht⟩ := hx
    exact ⟨d, m, G, p, v i, hG, hv, ht i⟩
  have hK := mixed_mass (σ := σ) (fun i => T i ℓ) K
    (fun i => polar_mean (htrace i) hl)
    (he.mono fun _ hx => ⟨hx.1, fun i => (hx.2.2 i).1⟩)
  have hend : K n =ᵐ[σ] k := he.mono fun _ hx => hx.2.1
  let U := fun f x => ∑ i, T i f x
  let S := fun x => ∑ i, R i x
  refine ⟨U, S, ⟨integrable_finsetSum _ (fun i _ => (hs i).1), ?_, ?_⟩, ?_, ?_,
    (hK n le_rfl).1.congr hend, (integral_congr_ae hend.symm).trans (hK n le_rfl).2⟩
  · filter_upwards [hp] with x hx
    obtain ⟨d, m, G, p, v, hG, hv, ht⟩ := hx
    refine ⟨d, n * m, G, p, fun l => v (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2,
      hG, hv, ?_, ?_⟩
    · exact (Finset.sum_congr rfl fun i _ => (ht i).1).trans
        (mixed_concat v (fun u => pullbackMetricCoefficients h G p u u))
    intro f hf
    exact (Finset.sum_congr rfl fun i _ => (ht i).2 f hf).trans
      (mixed_concat v (nativeDiscLevi (f ∘ G) p))
  · intro f g hf hg
    have hfg (i) := (hs i).2 f g hf hg
    simp only [U, Finset.mul_sum]
    refine ⟨integrable_finsetSum _ (fun i _ => (hfg i).1),
      integrable_finsetSum _ (fun i _ => (hfg i).2.1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (hfg i).1),
      integral_finsetSum _ (fun i _ => (hfg i).2.1)]
    exact Finset.sum_congr rfl fun i _ => (hfg i).2.2
  · filter_upwards [he] with x hx
    exact (mixed_endpoint (fun l => K l x) (fun i => T i ℓ x) hx.1
      (fun i => (hx.2.2 i).1)).trans hx.2.1
  unfold S
  rw [integral_finsetSum _ (fun i _ => (hs i).1)]
  calc
    _ ≤ ∑ _i : Fin n, C * σ.real univ := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hi, hmass⟩ := hK i.val i.isLt.le
      have hle := integral_mono_ae (hs i).1 (hi.const_mul C) (he.mono fun _ hx => (hx.2.2 i).2)
      rwa [integral_const_mul, hmass] at hle
    _ = _ := by simp

end DifferentialGeometry.PDE.RicciFlow
end
