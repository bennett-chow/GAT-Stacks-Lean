/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.SupportedLipschitzApproximation

/-! Smooth recovery on actual volume observations. A finite nonnegative density
and the prescribed support set identify each observed integral with a weighted
volume integral. Support-preserving H1 smoothing therefore has vanishing
observed scalar error and arbitrarily small observed energy cost, even when
the densities vary with the member of the sequence. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smoothing on an actual finite-density restricted-volume observation retains
its domain and makes the observed scalar error and energy increase arbitrarily small. -/
theorem exists_smooth_energy_approx_on_volume_observation
    (g : SmoothRiemannianMetric I M) (U D : Set M) (hD : MeasurableSet D)
    (σ : Measure D) (c : ℝ≥0)
    (hσ : σ.map Subtype.val = c • (riemannianVolumeMeasure I M g).restrict U)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hsupp : tsupport f ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧
      Integrable (fun x : D => F x ^ 2) σ ∧
      Integrable (fun x : D => (F x - f x) ^ 2) σ ∧
      (∫ x : D, (F x - f x) ^ 2 ∂σ) < ε ∧
      Integrable (fun x : D => normGradSqFun g F x) σ ∧
      (∫ x : D, normGradSqFun g F x ∂σ) <
        (∫ x : D, normGradSqFun g f x ∂σ) + ε := by
  let μ := riemannianVolumeMeasure I M g
  let α : ℝ := ε / ((c : ℝ) + 1)
  have hα : 0 < α := div_pos hε (by positivity)
  have hαc : (c : ℝ) * α < ε := by
    have he : α * ((c : ℝ) + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [he, hα]
  obtain ⟨F, hF, hFc, hFs, hei, he, hE⟩ :=
    Sobolev.exists_supported_smooth_energy_approx_of_compact_lipschitz g U hf hc
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hh => hx (hsupp hh))) hα
  have hInt (a : M → ℝ) (ha : ∀ x ∉ U, a x = 0) :
      (∫ x : D, a x ∂σ) = (c : ℝ) * ∫ x, a x ∂μ := by
    rw [← (MeasurableEmbedding.subtype_coe hD).integral_map, hσ,
      integral_smul_nnreal_measure, setIntegral_eq_integral_of_forall_compl_eq_zero ha]
    rfl
  have hComp (a : M → ℝ) (ha : Integrable a μ) : Integrable (fun x : D => a x) σ := by
    apply (MeasurableEmbedding.subtype_coe hD).integrable_map_iff.mp
    rw [hσ]
    exact ha.restrict.smul_measure_nnreal
  have herror0 : ∀ x ∉ U, (F x - f x) ^ 2 = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hFs hh)),
      image_eq_zero_of_notMem_tsupport (fun hh => hx (hsupp hh)), sub_self, zero_pow (by decide)]
  have hgrad0 {a : M → ℝ} (ha : tsupport a ⊆ U) : ∀ x ∉ U, normGradSqFun g a x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun hh => hx (ha (tsupport_normGradSqFun_subset g a hh)))
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hEi : Integrable (normGradSqFun g F) μ :=
    (normGradSqFun_contMDiff g hF).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hFc)
  have hFi : Integrable (fun x => F x ^ 2) μ :=
    (hF.continuous.memLp_of_hasCompactSupport hFc (p := 2) (μ := μ)).integrable_sq
  refine ⟨F, hF, hFc, hFs, hComp _ hFi, hComp _ hei, ?_, hComp _ hEi, ?_⟩
  · rw [hInt _ herror0]
    exact (mul_le_mul_of_nonneg_left he.le c.coe_nonneg).trans_lt hαc
  · rw [hInt _ (hgrad0 hFs), hInt _ (hgrad0 hsupp)]
    have hh := mul_le_mul_of_nonneg_left hE.le c.coe_nonneg
    nlinarith only [hh, hαc]


/-- Each compact Lipschitz member can be smoothed on its original observation
domain with a vanishing scalar error and a prescribed vanishing energy cost. -/
theorem exists_smooth_recovery_on_volume_observations
    (N : ℕ → Type*) [∀ n, TopologicalSpace (N n)] [∀ n, ChartedSpace H (N n)]
    [∀ n, IsManifold I ∞ (N n)] [∀ n, T2Space (N n)] [∀ n, SigmaCompactSpace (N n)]
    (g : ∀ n, SmoothRiemannianMetric I (N n)) (U D : ∀ n, Set (N n))
    (u : ∀ n, N n → ℝ) (L : ℕ → ℝ≥0)
    (hu : ∀ n x y, edist (u n x) (u n y) ≤ (L n : ℝ≥0∞) * riemannianEDistOf (g n) x y)
    (hc : ∀ n, HasCompactSupport (u n)) (hsupp : ∀ n, tsupport (u n) ⊆ U n)
    :
    let : ∀ n, MeasurableSpace (N n) := fun n => borel (N n)
    let : ∀ n, BorelSpace (N n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, Measure (D n)) (c : ℕ → ℝ≥0), (∀ n, MeasurableSet (D n)) →
    (∀ n, (σ n).map Subtype.val = c n • (riemannianVolumeMeasure I (N n) (g n)).restrict (U n)) →
    ∃ F : ∀ n, N n → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n)) ∧ (∀ n, HasCompactSupport (F n)) ∧
      (∀ n, tsupport (F n) ⊆ U n) ∧
      (∀ n, Integrable (fun x : D n => F n x ^ 2) (σ n)) ∧
      (∀ n, Integrable (fun x : D n => (F n x - u n x) ^ 2) (σ n)) ∧
      Tendsto (fun n => ∫ x : D n, (F n x - u n x) ^ 2 ∂σ n) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x : D n => normGradSqFun (g n) (F n) x) (σ n)) ∧
      ∀ n, (∫ x : D n, normGradSqFun (g n) (F n) x ∂σ n) ≤
        (∫ x : D n, normGradSqFun (g n) (u n) x ∂σ n) + 1 / ((n : ℝ) + 1) := by
  let : ∀ n, MeasurableSpace (N n) := fun n => borel (N n)
  let : ∀ n, BorelSpace (N n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ c hD hσ
  have hh (n : ℕ) := exists_smooth_energy_approx_on_volume_observation
    (g n) (U n) (D n) (hD n) (σ n) (c n) (hσ n) (hu n) (hc n) (hsupp n)
    (by positivity : 0 < 1 / ((n : ℝ) + 1))
  choose F hF hFc hFs hFi hei he hEi hE using hh
  refine ⟨F, hF, hFc, hFs, hFi, hei, ?_, hEi, fun n => (hE n).le⟩
  exact squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => (he n).le) tendsto_one_div_add_atTop_nhds_zero_nat

end RicciFlow.Analysis.Estimates
