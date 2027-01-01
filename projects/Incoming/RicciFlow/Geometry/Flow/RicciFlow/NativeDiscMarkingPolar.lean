/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCost

/-! # Polarized energy from a symmetric Levi trace -/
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

/-- Traces of holomorphic probes with a common reference trace
and symmetric integration on global smooth functions. -/
def nativeDiscSymmetricTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    {X : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y)
    (T : (Y → ℝ) → X → ℝ) (R : X → ℝ) : Prop :=
  Integrable R σ ∧
  (∀ᵐ x ∂σ, ∃ k m : ℕ, let N := EuclideanSpace ℂ (Fin k)
    ∃ (G : N → Y) (p : N) (v : Fin m → N),
      ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
      R x = (∑ i, pullbackMetricCoefficients h G p (v i) (v i)) ∧
      ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
        T f x = ∑ i, nativeDiscLevi (f ∘ G) p (v i)) ∧
  ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
    Integrable (fun x => f (j x) * T g x) σ ∧ Integrable (fun x => g (j x) * T f x) σ ∧
    (∫ x, f (j x) * T g x ∂σ) = ∫ x, g (j x) * T f x ∂σ

/-- Construct the energy, the mixed term and both signed transfers
from one symmetric trace. -/
def nativeDiscMarkingPolarContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) (T : (Y → ℝ) → X → ℝ) (R : X → ℝ),
    nativeDiscSymmetricTrace h σ j T R →
    ∃ D : (Y → ℝ) → X → ℝ,
      (∀ᵐ x ∂σ, ∃ k m : ℕ, let N := EuclideanSpace ℂ (Fin k)
        ∃ (G : N → Y) (p : N) (v : Fin m → N),
          ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
          R x = (∑ i, pullbackMetricCoefficients h G p (v i) (v i)) ∧
          ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
            D f x = (∑ i, ((fderiv ℝ (f ∘ G) p (v i)) ^ 2 +
              (fderiv ℝ (f ∘ G) p (Complex.I • v i)) ^ 2)) ∧
            T f x = ∑ i, nativeDiscLevi (f ∘ G) p (v i)) ∧
      ∀ W ℓ : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ W → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ℓ →
        (∫ x, T ℓ x ∂σ) = 0 ∧ Integrable (D W) σ ∧
        ∃ u q : X → ℝ, Integrable u σ ∧ Integrable q σ ∧
          (∀ᵐ x ∂σ, 0 ≤ D W x ∧ 0 ≤ q x ∧
            ∀ t : ℝ, 0 ≤ D W x * (t * t) + 2 * u x * t + q x) ∧
          (∫ x, ℓ (j x) * T ℓ x ∂σ) = -(∫ x, q x ∂σ) ∧
          ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
            (∫ x, ψ (W (j x)) * T ℓ x ∂σ) = -(∫ x, deriv ψ (W (j x)) * u x ∂σ)

section Calculus

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]

private lemma polar_levi (f g : N → ℝ) (p v : N)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    nativeDiscLevi (f * g) p v =
      f p * nativeDiscLevi g p v + g p * nativeDiscLevi f p v +
        (fderiv ℝ f p v * fderiv ℝ g p v +
          fderiv ℝ f p (Complex.I • v) * fderiv ℝ g p (Complex.I • v)) := by
  have he : fderiv ℝ (f * g) =ᶠ[𝓝 p]
      f • fderiv ℝ g + g • fderiv ℝ f := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with z hz hz'
    exact fderiv_mul (hz.differentiableAt (by decide)) (hz'.differentiableAt (by decide))
  have h₁ := hf.differentiableAt (by decide)
  have h₂ := hg.differentiableAt (by decide)
  have h₃ := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have h₄ := (hg.fderiv_right (m := 1) (by decide)).differentiableAt_one
  unfold nativeDiscLevi
  rw [he.fderiv_eq, fderiv_add (h₁.smul h₄) (h₂.smul h₃),
    fderiv_smul h₁ h₄, fderiv_smul h₂ h₃]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma polar_smooth (G : N → M) (p : N) (hG : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G p)
    (f : M → ℝ) (hf : ContMDiff II 𝓘(ℝ) ∞ f) : ContDiffAt ℝ 2 (f ∘ G) p := by
  let c := chartAt E (G p)
  have hx : G p ∈ c.source := mem_chart_source E _
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) (G p)
  have hg : ContDiffAt ℂ 2 (c ∘ G) p :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffAt_of_mem_maximalAtlas hc hx).of_le (by simp)).comp p hG)
  have ht := contMDiffAt_symm_of_mem_maximalAtlas
    (ComplexManifold.maximalAtlas_real hc) (c.map_source hx)
  have hf' : ContDiffAt ℝ 2 (f ∘ c.symm) (c (G p)) :=
    contMDiffAt_iff_contDiffAt.mp (((hf _).comp _ ht).of_le (by simp))
  apply (hf'.comp p (hg.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [hG.continuousAt (c.open_source.mem_nhds hx)] with z hz
  exact congrArg f (c.left_inv hz).symm

end Calculus

section Trace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
  {X : Type*} [MeasurableSpace X] {σ : Measure X} {j : X → Y}
  {T : (Y → ℝ) → X → ℝ} {R : X → ℝ}

private def polarForm (j : X → Y) (T : (Y → ℝ) → X → ℝ) (f g : Y → ℝ) (x : X) : ℝ :=
  T (f * g) x - (f (j x) * T g x + g (j x) * T f x)

omit [MeasurableSpace X] in
private lemma polar_repr {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (x : X) (G : N → Y) (p : N) {m : ℕ} (v : Fin m → N)
    (hG : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p) (hp : G p = j x)
    (ht : ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
      T f x = ∑ i, nativeDiscLevi (f ∘ G) p (v i))
    {f g : Y → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g) :
    polarForm j T f g x = ∑ i, (fderiv ℝ (f ∘ G) p (v i) * fderiv ℝ (g ∘ G) p (v i) +
      fderiv ℝ (f ∘ G) p (Complex.I • v i) * fderiv ℝ (g ∘ G) p (Complex.I • v i)) := by
  unfold polarForm
  rw [ht _ (hf.mul hg), ht _ hg, ht _ hf, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl := polar_levi (f ∘ G) (g ∘ G) p (v i) (polar_smooth G p hG f hf)
    (polar_smooth G p hG g hg)
  rw [show (f ∘ G) p = f (j x) from congrArg f hp,
    show (g ∘ G) p = g (j x) from congrArg g hp] at hl
  exact sub_eq_iff_eq_add'.mpr hl

variable {h : SmoothRiemannianMetric 𝓘(ℝ, F) Y}

private lemma polar_mean (ht : nativeDiscSymmetricTrace h σ j T R)
    {f : Y → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f) :
    Integrable (T f) σ ∧ (∫ x, T f x ∂σ) = 0 := by
  obtain ⟨hi, _, he⟩ := ht.2.2 (fun _ => 1) f contMDiff_const hf
  simp only [one_mul] at hi he
  refine ⟨hi, he.trans ?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [ht.2.1] with x hx
  obtain ⟨k, m, G, p, v, _, _, _, ht'⟩ := hx
  rw [ht' _ contMDiff_const]
  simp [Function.comp_def, nativeDiscLevi]

private lemma polar_green (ht : nativeDiscSymmetricTrace h σ j T R)
    {f g : Y → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g) :
    Integrable (polarForm j T f g) σ ∧
    (∫ x, f (j x) * T g x ∂σ) = -(∫ x, polarForm j T f g x / 2 ∂σ) := by
  obtain ⟨hi, hi', he⟩ := ht.2.2 f g hf hg
  obtain ⟨hm, hz⟩ := polar_mean ht (hf.mul hg)
  have hs : Integrable (fun x => f (j x) * T g x + g (j x) * T f x) σ := hi.add hi'
  refine ⟨hm.sub hs, ?_⟩
  unfold polarForm
  rw [integral_div, integral_sub hm hs, integral_add hi hi', hz, he]
  ring

private lemma polar_chain (ht : nativeDiscSymmetricTrace h σ j T R)
    {f g : Y → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, ψ (f (j x)) * T g x ∂σ) =
      -(∫ x, deriv ψ (f (j x)) * (polarForm j T f g x / 2) ∂σ) := by
  have hψ' : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ψ := contMDiff_iff_contDiff.mpr hψ
  have hcomp := hψ'.comp hf
  refine (polar_green ht hcomp hg).2.trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [ht.2.1] with x hx
  obtain ⟨k, m, G, p, v, hG, hp, _, hr⟩ := hx
  have hd (u) : fderiv ℝ ((ψ ∘ f) ∘ G) p u =
      deriv ψ (f (j x)) * fderiv ℝ (f ∘ G) p u := by
    rw [← hp]
    have ha := (polar_smooth G p hG f hf).differentiableAt (by decide)
    change fderiv ℝ (ψ ∘ (f ∘ G)) p u = _
    rw [(((hψ.differentiable (by simp)) (f (G p))).hasDerivAt.comp_hasFDerivAt p
      ha.hasFDerivAt).fderiv]
    rfl
  simp only [polar_repr x G p v hG hp hr hcomp hg, polar_repr x G p v hG hp hr hf hg,
    hd, mul_assoc, ← mul_add, ← Finset.mul_sum, mul_div_assoc]

private lemma polar_pos (ht : nativeDiscSymmetricTrace h σ j T R)
    {f g : Y → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g) :
    ∀ᵐ x ∂σ, 0 ≤ polarForm j T f f x ∧ 0 ≤ polarForm j T g g x / 2 ∧
      ∀ t : ℝ, 0 ≤ polarForm j T f f x * (t * t) +
        2 * (polarForm j T f g x / 2) * t + polarForm j T g g x / 2 := by
  filter_upwards [ht.2.1] with x hx
  obtain ⟨k, m, G, p, v, hG, hp, _, hr⟩ := hx
  rw [polar_repr x G p v hG hp hr hf hf, polar_repr x G p v hG hp hr hf hg,
    polar_repr x G p v hG hp hr hg hg]
  refine ⟨Finset.sum_nonneg fun _ _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),
    div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg
      (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num), ?_⟩
  intro t
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  generalize fderiv ℝ (f ∘ G) p (v i) = a
  generalize fderiv ℝ (f ∘ G) p (Complex.I • v i) = b
  generalize fderiv ℝ (g ∘ G) p (v i) = c
  generalize fderiv ℝ (g ∘ G) p (Complex.I • v i) = d
  linarith only [sq_nonneg (a * t), sq_nonneg (a * t + c),
    sq_nonneg (b * t), sq_nonneg (b * t + d)]

end Trace

/-- The diagonal of the polarized trace gives the full paired energy.
Half the polarized trace gives the mixed term in the signed transfer. -/
theorem native_disc_marking_polar : nativeDiscMarkingPolarContract := by
  intro F _ _ _ Y _ _ _ h X _ σ j T R ht
  refine ⟨fun f => polarForm j T f f, ?_, ?_⟩
  · filter_upwards [ht.2.1] with x hx
    obtain ⟨k, m, G, p, v, hG, hp, hr, he⟩ := hx
    refine ⟨k, m, G, p, v, hG, hp, hr, fun f hf => ⟨?_, he f hf⟩⟩
    simpa only [sq] using polar_repr x G p v hG hp he hf hf
  intro W ℓ hw hl
  refine ⟨(polar_mean ht hl).2, (polar_green ht hw hw).1,
    fun x => polarForm j T W ℓ x / 2, fun x => polarForm j T ℓ ℓ x / 2,
    (polar_green ht hw hl).1.div_const 2, (polar_green ht hl hl).1.div_const 2,
    polar_pos ht hw hl, (polar_green ht hl hl).2, polar_chain ht hw hl⟩

end DifferentialGeometry.PDE.RicciFlow
end
