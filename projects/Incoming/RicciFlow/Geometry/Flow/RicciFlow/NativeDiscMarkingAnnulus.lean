/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingShell

/-! # Cofactor estimates on the annulus of a smooth cutoff -/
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

/-- Projective eigenvalue estimates on the inner ball and the
transition of an outer cutoff. The cutoff's Levi bound refers only
to probes bounded in the fixed ambient metric. -/
def nativeDiscAnnulusTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (S : Set X) (n : ℕ) : Prop :=
  ∃ c D M : ℝ, 0 < c ∧ 0 < D ∧ 0 < M ∧
    (∀ y ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (2 * (n + 1)) ≤ σ.real (Metric.ball y r)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure S, ∀ᶠ y in 𝓝[S] a,
      ∃ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f ∧
        (∀ x, f (j x) ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝 y, f (j x) = 1) ∧
        (∀ x, x ∉ Metric.ball a t → f (j x) = 0 ∧ ∀ᶠ z in 𝓝 (j x), f z = 0) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ∃ (ℓ : Y → ℝ) (u v : X → ℝ) (C B : ℝ),
            ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ ∧ nativeDiscDiagonalTrace h σ j ℓ n C u v ∧
            ∀ᵐ x ∂σ, (x ∈ Metric.ball y r → D ≤ r ^ 2 * u x ∧ D ≤ r ^ 2 * v x) ∧
              ((∀ᶠ z in 𝓝 (j x), f z = f (j x)) ∨
                (|ℓ (j x) - B| ≤ M ∧ v x ≤ u x ∧ 1 ≤ u x ∧ u x ≤ M / t ^ 2 ∧
                  ∀ d : ℕ, let N := EuclideanSpace ℂ (Fin d)
                  ∀ (G : N → Y) (p w : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p →
                    G p = j x → pullbackMetricCoefficients h G p w w ≤ C →
                    |nativeDiscLevi (f ∘ G) p w| ≤ M / t ^ 2))

/-- The mixed coefficients sum to the required trace on one
and the same measure, including on curves. -/
def nativeDiscMarkingAnnulusContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (S : Set X) (n : ℕ),
    nativeDiscAnnulusTest h σ j S n → nativeDiscShellTest h σ j S (2 * (n + 1))

open private diagDensity diag_ends diag_coeff diag_sum diag_trace from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingDiagonal
open private mixed_concat mixed_endpoint from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPowers

private lemma annulus_bound {n : ℕ} (i : Fin (n + 1)) {a b A : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (hA : a ≤ A)
    (L : Fin (n + 1) → ℝ) (hL : ∀ l, |L l| ≤ A) :
    let z := a ^ i.val / (n + 1 : ℝ)
    let w := ((n : ℝ) - i.val + i.val * (b / a)) * z / n
    |z * L 0 + w * (∑ l : Fin n, L l.succ)| ≤ A ^ (n + 1) := by
  intro z w
  have ha' := zero_lt_one.trans_le ha
  have hi := Nat.le_of_lt_succ i.isLt
  obtain ⟨hz, hw, hsum, _⟩ := diag_coeff _ _ ha' hb i
  have hratio := mul_le_mul_of_nonneg_left ((div_le_one ha').mpr hba)
    (Nat.cast_nonneg (α := ℝ) i.val)
  have htop : diagDensity n a b i.val ≤ A ^ n := by
    calc
      _ ≤ (n + 1 : ℝ) * z := mul_le_mul_of_nonneg_right (by linarith) hz
      _ = a ^ i.val := by unfold z; field_simp
      _ ≤ a ^ n := pow_le_pow_right₀ ha hi
      _ ≤ _ := pow_le_pow_left₀ ha'.le hA _
  have hpos := ha'.trans_le hA
  have hmax : A * (z + w * n) ≤ A ^ (n + 1) := by
    rw [hsum, pow_succ, mul_comm (A ^ n)]
    exact mul_le_mul_of_nonneg_left htop hpos.le
  refine abs_le.mpr ⟨?_, (diag_trace L (fun l => (abs_le.mp (hL l)).2) z w hz hw).trans hmax⟩
  have hu := (diag_trace (fun l => -L l)
    (fun l => neg_le.mp (abs_le.mp (hL l)).1) z w hz hw).trans hmax
  simp only [Finset.sum_neg_distrib, mul_neg, ← neg_add] at hu
  exact neg_le.mp hu

private lemma annulus_const {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {p : N} {f : N → ℝ} {b : ℝ} (he : ∀ᶠ z in 𝓝 p, f z = b) (w : N) :
    nativeDiscLevi f p w = 0 := by
  have he' : f =ᶠ[𝓝 p] fun _ => b := he
  have h₁ : fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ (fun _ : N => b) := he'.fderiv
  unfold nativeDiscLevi
  rw [h₁.fderiv_eq]
  simp

/-- Add the diagonal operators before forgetting their frames. The
same sum gives the concentrated density and the cutoff error. -/
theorem native_disc_marking_annulus : nativeDiscMarkingAnnulusContract := by
  intro F _ _ Y _ _ _ h X _ _ σ j S n htest
  obtain ⟨c, D, M, hc, hD, hM, hmass, ht⟩ := htest
  let Q := (n + 1 : ℝ) * M ^ (n + 1)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨c, D ^ (n + 1), M + Q, hc, by positivity, by positivity, hmass, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin] with t h₀ ht'
  have ht₀ : 0 < t := ht'
  intro a ha
  filter_upwards [h₀ a ha] with y hy
  obtain ⟨f, hf, hbound, hone, hout, hr⟩ := hy
  refine ⟨f, hf, hbound, hone, ?_⟩
  filter_upwards [hr] with r hr₀
  obtain ⟨ℓ, u, v, C, B, hl, ⟨T, R, hs, he⟩, herr⟩ := hr₀
  let U := fun g x => ∑ i, T i g x
  let W := fun x => ∑ i, R i x
  refine ⟨U, W, ℓ, B, ⟨integrable_finsetSum _ (fun i _ => (hs i).1), ?_, ?_⟩, hl, ?_⟩
  · filter_upwards [he] with x hx
    obtain ⟨hu, hv, d, G, p, e, hG, hp, _, _, _, hrep⟩ := hx
    let z := fun i : Fin (n + 1) => u x ^ i.val / (n + 1 : ℝ)
    let w := fun i : Fin (n + 1) => ((n : ℝ) - i.val + i.val * (v x / u x)) * z i / n
    let l := fun i => (Fin.cons (Real.sqrt (z i) • e 0)
      (fun k : Fin n => Real.sqrt (w i) • e k.succ) : Fin (n + 1) → EuclideanSpace ℂ (Fin d))
    refine ⟨d, (n + 1) * (n + 1), G, p,
      fun k => l (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, hG, hp, ?_, ?_⟩
    · refine Eq.trans ?_ (mixed_concat l (fun e => pullbackMetricCoefficients h G p e e))
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hz, hw, _⟩ := diag_coeff _ _ hu hv i
      refine (hrep i).1.trans (diag_sum e (fun r => pullbackMetricCoefficients h G p r r)
        (z i) (w i) hz hw ?_)
      intro b r
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      ring
    intro g hg
    refine Eq.trans ?_ (mixed_concat l (nativeDiscLevi (g ∘ G) p))
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hz, hw, _⟩ := diag_coeff _ _ hu hv i
    refine ((hrep i).2 g hg).trans (diag_sum e (nativeDiscLevi (g ∘ G) p) (z i) (w i) hz hw ?_)
    intro b r
    unfold nativeDiscLevi
    rw [smul_comm Complex.I b r]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  · intro g k hg hk
    have hgk (i) := (hs i).2 g k hg hk
    simp only [U, Finset.mul_sum]
    refine ⟨integrable_finsetSum _ (fun i _ => (hgk i).1),
      integrable_finsetSum _ (fun i _ => (hgk i).2.1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (hgk i).1),
      integral_finsetSum _ (fun i _ => (hgk i).2.1)]
    exact Finset.sum_congr rfl fun i _ => (hgk i).2.2
  filter_upwards [he, herr] with x hx hpoint
  obtain ⟨hu, hv, d, G, p, e, hG, hp, hH, h₁, h₂, hrep⟩ := hx
  have hd : 1 + U ℓ x = u x ^ n * v x := by
    obtain ⟨hstart, hend⟩ := diag_ends n _ (v x) hu
    refine (mixed_endpoint (diagDensity n (u x) (v x)) (fun i => T i ℓ x) hstart ?_).trans hend
    intro i
    rw [(hrep i).2 ℓ hl, h₁]
    simp only [h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (diag_coeff _ _ hu hv i).2.2.2
  have hz (b : ℝ) (hcst : ∀ᶠ z in 𝓝 (j x), f z = b) : U f x = 0 := by
    have hh : Tendsto G (𝓝 p) (𝓝 (j x)) := hp ▸ hG.continuousAt.tendsto
    have hl₀ := annulus_const (f := f ∘ G) (p := p) (b := b) (hh.eventually hcst)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hrep i).2 f hf]
    simp [hl₀]
  rw [hd]
  refine ⟨mul_nonneg (pow_nonneg hu.le _) hv, ?_, fun hn =>
    ⟨(hout x hn).1, hz 0 (hout x hn).2⟩, ?_⟩
  · intro hm
    obtain ⟨hL, hR⟩ := hpoint.1 hm
    rw [pow_succ, pow_mul]
    exact (mul_le_mul (pow_le_pow_left₀ hD.le hL n) hR hD.le
      (pow_nonneg (hD.le.trans hL) _)).trans_eq (by rw [mul_pow]; ring)
  intro hn
  rcases hpoint.2 with hflat | ⟨hshift, hvu, hu₁, htop, hcut⟩
  · exact (hn (hz _ hflat)).elim
  refine ⟨hshift.trans (le_add_of_nonneg_right hQ), ?_⟩
  calc
    |U f x| ≤ ∑ i, |T i f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n + 1), (M / t ^ 2) ^ (n + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [(hrep i).2 f hf]
      exact annulus_bound i hu₁ hv hvu htop _ (fun l => hcut d G p (e l) hG hp (hH l))
    _ = Q / t ^ (2 * (n + 1)) := by
      simp only [Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_succ, div_pow, pow_mul, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left hM.le) (by positivity)

end DifferentialGeometry.PDE.RicciFlow
end
