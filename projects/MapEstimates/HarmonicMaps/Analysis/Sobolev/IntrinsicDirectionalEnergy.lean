/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicDirectionalIntegrability
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds


/-! # Original-support intrinsic directional energy

Local smoothness of the direction suffices on every compact support. Only the
auxiliary direction is extended; the map, weak gradient and metric volume stay
unchanged. The pointwise estimate is the metric Cauchy--Schwarz inequality.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- The squared weak derivative in a specified tangent direction. -/
def weakIntrinsicDirectionalEnergyDensity
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  ∑ a, (g.inner x ((hu a).weakGrad x) (X x)) ^ 2

/-- Directional energy is nonnegative for every specified representative. -/
theorem weakIntrinsicDirectionalEnergyDensity_nonneg
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) (x : M) :
    0 ≤ weakIntrinsicDirectionalEnergyDensity hu X x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The original metric bounds the directional weak derivative by Dirichlet
energy without a dimension factor. -/
theorem weakIntrinsicDirectionalEnergyDensity_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) (x : M) :
    weakIntrinsicDirectionalEnergyDensity hu X x ≤
      g.inner x (X x) (X x) * weakIntrinsicEnergyDensity hu x := by
  unfold weakIntrinsicDirectionalEnergyDensity weakIntrinsicEnergyDensity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simpa only [mul_comm] using
    SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x ((hu a).weakGrad x) (X x)

/-- Locally smooth directions have finite directional energy on original
compact supports, with the original map and Riemannian volume. -/
theorem integrableOn_weakIntrinsicDirectionalEnergyDensity
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x)
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) U) :
    IntegrableOn (weakIntrinsicDirectionalEnergyDensity hu X) K
      (riemannianVolumeMeasure I M g) := by
  apply integrable_finsetSum
  intro a _
  exact ((hu a).hasWeakGrad.pairing_memLp_on_of_contMDiffOn
    (hu a).memLp_grad X hK hU hKU hX).integrable_sq

/-- A uniform metric error bound yields its squared energy cost on any measurable
subset of an original compact support. No map or measure is transported. -/
theorem integral_weakIntrinsicDirectionalEnergyDensity_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x)
    {K U S : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) U)
    (hS : MeasurableSet S) (hSK : S ⊆ K) {C : ℝ}
    (hbound : ∀ x ∈ S, Real.sqrt (g.inner x (X x) (X x)) ≤ C) :
    ∫ x in S, weakIntrinsicDirectionalEnergyDensity hu X x ∂riemannianVolumeMeasure I M g ≤
      C ^ 2 * ∫ x in S, weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  have hdir := (integrableOn_weakIntrinsicDirectionalEnergyDensity hu X hK hU hKU hX).mono_set hSK
  have he := (integrable_weakIntrinsicEnergyDensity hu).integrableOn (s := S)
  rw [← integral_const_mul]
  apply setIntegral_mono_on hdir (he.const_mul _) hS
  intro x hx
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (hbound x hx)
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hC).mpr (hbound x hx)
  rw [Real.sq_sqrt (metric_inner_self_nonneg g x (X x))] at hs
  exact (weakIntrinsicDirectionalEnergyDensity_le hu X x).trans
    (mul_le_mul_of_nonneg_right hs (weakIntrinsicEnergyDensity_nonneg hu x))

/-- Comparison with another direction separates its derivative from the
squared metric error, using the same weak gradient representative. -/
theorem weakIntrinsicDirectionalEnergyDensity_le_two_mul_add
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X Y : (x : M) → TangentSpace I x) (x : M) :
    weakIntrinsicDirectionalEnergyDensity hu X x ≤
      2 * weakIntrinsicDirectionalEnergyDensity hu Y x +
      2 * weakIntrinsicDirectionalEnergyDensity hu (fun x => X x - Y x) x := by
  unfold weakIntrinsicDirectionalEnergyDensity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [map_sub]
  nlinarith [sq_nonneg (g.inner x ((hu a).weakGrad x) (X x) -
    2 * g.inner x ((hu a).weakGrad x) (Y x))]

/-- Transfer directional energy across a uniform metric error on the original
measurable integration set; only smooth auxiliary directions are extended. -/
theorem integral_weakIntrinsicDirectionalEnergyDensity_comparison
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X Y : (x : M) → TangentSpace I x)
    {K U S : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle I M)) U)
    (hS : MeasurableSet S) (hSK : S ⊆ K) {C : ℝ}
    (hbound : ∀ x ∈ S,
      Real.sqrt (g.inner x (X x - Y x) (X x - Y x)) ≤ C) :
    ∫ x in S, weakIntrinsicDirectionalEnergyDensity hu X x ∂riemannianVolumeMeasure I M g ≤
      2 * (∫ x in S, weakIntrinsicDirectionalEnergyDensity hu Y x
        ∂riemannianVolumeMeasure I M g) +
      2 * C ^ 2 * ∫ x in S, weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  let Z := fun x => X x - Y x
  have hZ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) U := hX.sub_section hY
  have hix := (integrableOn_weakIntrinsicDirectionalEnergyDensity hu X hK hU hKU hX).mono_set hSK
  have hiy := (integrableOn_weakIntrinsicDirectionalEnergyDensity hu Y hK hU hKU hY).mono_set hSK
  have hiz := (integrableOn_weakIntrinsicDirectionalEnergyDensity hu Z hK hU hKU hZ).mono_set hSK
  have hb := integral_weakIntrinsicDirectionalEnergyDensity_le hu Z hK hU hKU hZ hS hSK hbound
  calc
    _ ≤ ∫ x in S, (2 * weakIntrinsicDirectionalEnergyDensity hu Y x +
        2 * weakIntrinsicDirectionalEnergyDensity hu Z x) ∂riemannianVolumeMeasure I M g :=
      setIntegral_mono_on hix ((hiy.const_mul 2).add (hiz.const_mul 2)) hS
        (fun x _ => weakIntrinsicDirectionalEnergyDensity_le_two_mul_add hu X Y x)
    _ = 2 * ∫ x in S, weakIntrinsicDirectionalEnergyDensity hu Y x ∂riemannianVolumeMeasure I M g +
        2 * (∫ x in S, weakIntrinsicDirectionalEnergyDensity hu Z x
          ∂riemannianVolumeMeasure I M g) := by
      rw [integral_add (hiy.const_mul 2) (hiz.const_mul 2), integral_const_mul,
        integral_const_mul]
    _ ≤ _ := by linarith

/-- Scaling the actual direction squares its scalar in the original weak energy. -/
theorem weakIntrinsicDirectionalEnergyDensity_const_smul
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) (c : ℝ) (x : M) :
    weakIntrinsicDirectionalEnergyDensity hu (fun q => c • X q) x =
      c ^ 2 * weakIntrinsicDirectionalEnergyDensity hu X x := by
  unfold weakIntrinsicDirectionalEnergyDensity
  simp only [map_smul, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- A lower separation bound normalizes an initial direction while retaining
its original integration support, representatives and metric volume. -/
theorem scaled_directional_energy_normalize_le
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) {S : Set M}
    (hI : IntegrableOn (weakIntrinsicDirectionalEnergyDensity hu X) S
      (riemannianVolumeMeasure I M g)) {r d τ B : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hsep : τ * r ≤ d)
    (hB : r ^ (-(Module.finrank ℝ E : ℝ)) *
      (∫ q in S, weakIntrinsicDirectionalEnergyDensity hu X q
        ∂riemannianVolumeMeasure I M g) ≤ B) :
    IntegrableOn (weakIntrinsicDirectionalEnergyDensity hu (fun q => d⁻¹ • X q)) S
      (riemannianVolumeMeasure I M g) ∧
    r ^ (2 - (Module.finrank ℝ E : ℝ)) *
      (∫ q in S, weakIntrinsicDirectionalEnergyDensity hu (fun q => d⁻¹ • X q) q
        ∂riemannianVolumeMeasure I M g) ≤ (τ ^ 2)⁻¹ * B := by
  have hd : 0 < d := (mul_pos hτ hr).trans_le hsep
  have heq : weakIntrinsicDirectionalEnergyDensity hu (fun q => d⁻¹ • X q) =
      fun q => (d⁻¹) ^ 2 * weakIntrinsicDirectionalEnergyDensity hu X q := by
    funext q
    exact weakIntrinsicDirectionalEnergyDensity_const_smul hu X d⁻¹ q
  rw [heq]
  refine ⟨hI.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hB0 : 0 ≤ B := (mul_nonneg (Real.rpow_pos_of_pos hr _).le
    (integral_nonneg fun q => weakIntrinsicDirectionalEnergyDensity_nonneg hu X q)).trans hB
  have hf : (r / d) ^ 2 ≤ (τ ^ 2)⁻¹ := by
    have hh : r / d ≤ 1 / τ := (div_le_div_iff₀ hd hτ).mpr (by nlinarith)
    have hsq := (sq_le_sq₀ (div_nonneg hr.le hd.le) (by positivity : 0 ≤ 1 / τ)).mpr hh
    simpa only [one_div, inv_pow] using hsq
  have hp : r ^ (2 - (Module.finrank ℝ E : ℝ)) =
      r ^ 2 * r ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1
  calc
    _ = (r / d) ^ 2 * (r ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ q in S, weakIntrinsicDirectionalEnergyDensity hu X q
          ∂riemannianVolumeMeasure I M g) := by rw [hp]; ring
    _ ≤ (r / d) ^ 2 * B := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hf hB0


/-- A direction is controlled by two comparison directions and their actual error. -/
theorem weakIntrinsicDirectionalEnergyDensity_le_four_add_two
    {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (D X Y : (q : M) → TangentSpace I q) (q : M) :
    weakIntrinsicDirectionalEnergyDensity hu D q ≤
      4 * weakIntrinsicDirectionalEnergyDensity hu X q +
      4 * weakIntrinsicDirectionalEnergyDensity hu Y q +
      2 * weakIntrinsicDirectionalEnergyDensity hu (fun q => X q - Y q - D q) q := by
  unfold weakIntrinsicDirectionalEnergyDensity
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [map_sub, map_sub]
  nlinarith [sq_nonneg (g.inner q ((hu a).weakGrad q) (X q) +
    g.inner q ((hu a).weakGrad q) (Y q)),
    sq_nonneg (2 * (g.inner q ((hu a).weakGrad q) (X q) -
      g.inner q ((hu a).weakGrad q) (Y q)) - g.inner q ((hu a).weakGrad q) (D q))]


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
