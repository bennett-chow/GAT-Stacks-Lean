import IndexTheory.Geometry.APSCylinderWhitneyKernel
import IndexTheory.Geometry.APSModeUniformBound
import IndexTheory.Geometry.EtaEvenSmallTimeUnconditional3

/-!
# The collar diagonal limit (A4-coll)

On the half-cylinder `(0, ∞) × Y`, the collar supertrace density of the APS cylinder kernels
`collarDensity_t = tr(K^ev_t − K^{ev,adj}_t) + tr(K^odd_t − K^{odd,adj}_t)` (on the diagonal) is twice the
B06 density `apsCylinderTraceDensity`: the odd kernels use the same one-dimensional kernels over the
star-transported eigenforms, whose pointwise densities are the same. With a cutoff `w = 1` near `u = 0`
(the density concentrates within `O(√t)` of the boundary) and B06,
`∫ w · collarDensity_t → −2 η̄_ev(Y)` as `t → 0⁺`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace CollarLimit

open SpectralEta

local instance finAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

local instance finEven (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.EvenFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

local instance finOdd (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.OddFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

/-- The trace as a continuous linear functional. -/
def trCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (F →L[ℝ] F) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ F).comp (ContinuousLinearMap.coeLM ℝ (M := F) (N₃ := F)))

theorem trCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F →L[ℝ] F) : trCLM F f = LinearMap.trace ℝ F f.toLinearMap := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

section Traces

theorem pairCovec_pairVec
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    W.pairCovec g φ y (W.pairVec φ y) = pairDensity g φ y := by
  show W.formCovec g 0 φ.1 y (W.ι 0 y (φ.1 y)) + W.formCovec g 2 φ.2 y (W.ι 2 y (φ.2 y)) =
    pairDensity g φ y
  rw [Whitney.Data.formCovec_apply, Whitney.Data.formCovec_apply]
  erw [W.ρ_ι, W.ρ_ι]
  rfl

theorem oddPairCovec_oddPairVec
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) :
    W.oddPairCovec g φ y (W.oddPairVec φ y) = oddPairDensity g φ y := by
  show W.formCovec g 1 φ.1 y (W.ι 1 y (φ.1 y)) + W.formCovec g 3 φ.2 y (W.ι 3 y (φ.2 y)) =
    oddPairDensity g φ y
  rw [Whitney.Data.formCovec_apply, Whitney.Data.formCovec_apply]
  erw [W.ρ_ι, W.ρ_ι]
  rfl

theorem trace_modeKernelTerm (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    trCLM (Whitney.Data.EvenFibre W.n) (W.modeKernelTerm g k φ y y) = k * pairDensity g φ y := by
  have e : (W.modeKernelTerm g k φ y y).toLinearMap =
      (W.pairCovec g φ y).toLinearMap.smulRight (k • W.pairVec φ y) := rfl
  rw [trCLM_apply, e, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, map_smul,
    pairCovec_pairVec, smul_eq_mul]

theorem trace_oddModeKernelTerm (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) :
    trCLM (Whitney.Data.OddFibre W.n) (W.oddModeKernelTerm g k φ y y) =
      k * oddPairDensity g φ y := by
  have e : (W.oddModeKernelTerm g k φ y y).toLinearMap =
      (W.oddPairCovec g φ y).toLinearMap.smulRight (k • W.oddPairVec φ y) := rfl
  rw [trCLM_apply, e, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, map_smul,
    oddPairCovec_oddPairVec, smul_eq_mul]

/-- The trace of a mode-kernel series on the diagonal. -/
theorem trace_modeKernelSeries {ι : Type*} (k : ι → ℝ → ℝ → ℝ)
    (φ : ι → DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (p : ℝ × M)
    (hs : Summable fun i => W.modeKernelTerm g (k i p.1 p.1) (φ i) p.2 p.2) :
    trCLM (Whitney.Data.EvenFibre W.n) (W.modeKernelSeries g k φ p p) =
      ∑' i, k i p.1 p.1 * pairDensity g (φ i) p.2 := by
  rw [Whitney.Data.modeKernelSeries, (trCLM _).map_tsum hs]
  exact tsum_congr fun i => trace_modeKernelTerm W g _ _ _

theorem trace_oddModeKernelSeries {ι : Type*} (k : ι → ℝ → ℝ → ℝ)
    (φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (p : ℝ × M)
    (hs : Summable fun i => W.oddModeKernelTerm g (k i p.1 p.1) (φ i) p.2 p.2) :
    trCLM (Whitney.Data.OddFibre W.n) (W.oddModeKernelSeries g k φ p p) =
      ∑' i, k i p.1 p.1 * oddPairDensity g (φ i) p.2 := by
  rw [Whitney.Data.oddModeKernelSeries, (trCLM _).map_tsum hs]
  exact tsum_congr fun i => trace_oddModeKernelTerm W g _ _ _

end Traces

section Collar

variable [T2Space M] [CompactSpace M] (o : ManifoldOrientation 𝓘(ℝ, E) M 3)

/-- **The collar supertrace density** of the APS cylinder kernels on the diagonal. -/
def collarDensity (t : ℝ) (p : ℝ × M) : ℝ :=
  trCLM (Whitney.Data.EvenFibre W.n) (apsCylinderKernel W g o t p p - apsCylinderKernelAdj W g o t p p) +
    trCLM (Whitney.Data.OddFibre W.n)
      (apsCylinderKernelOdd W g o t p p - apsCylinderKernelOddAdj W g o t p p)

/-- Termwise summability on the diagonal for `0 < t ≤ 1`, `u ≥ 0`. -/
theorem summable_terms {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {p : ℝ × M} (hp : 0 ≤ p.1) :
    (Summable fun i => W.modeKernelTerm g (apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1)
      (evenSigForm g o i) p.2 p.2) ∧
    (Summable fun i => W.modeKernelTerm g (apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1)
      (evenSigForm g o i) p.2 p.2) ∧
    (Summable fun i => W.oddModeKernelTerm g (apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1)
      (Collar.evenOddStar g o (evenSigForm g o i)) p.2 p.2) ∧
    (Summable fun i => W.oddModeKernelTerm g (apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1)
      (Collar.evenOddStar g o (evenSigForm g o i)) p.2 p.2) := by
  obtain ⟨m, hm, hm0, hdom⟩ := exists_apsMode_uniform_le g o ht ht1
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_pairKernel_le g
  obtain ⟨C', hC'0, hC'⟩ := W.exists_norm_oddPairKernel_le g
  have hρ : ∀ i, Real.sqrt (pairDensity g (evenSigForm g o i) p.2) *
      Real.sqrt (pairDensity g (evenSigForm g o i) p.2) =
      Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2) := fun i => by
    rw [← Real.sqrt_mul (pairDensity_nonneg g _ p.2)]
    rfl
  have hρo : ∀ i, Real.sqrt (oddPairDensity g (Collar.evenOddStar g o (evenSigForm g o i)) p.2) *
      Real.sqrt (oddPairDensity g (Collar.evenOddStar g o (evenSigForm g o i)) p.2) =
      Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2) := fun i => by
    rw [← Real.sqrt_mul (oddPairDensity_nonneg g _ p.2), oddPairDensity_evenOddStar]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded (hm.mul_left C) fun i => ?_
    rw [W.norm_modeKernelTerm]
    have h1 := hC (evenSigForm g o i) p.2 p.2
    have h2 := (hdom i t le_rfl ht1 p.1 p.1 p.2 p.2 hp hp).1
    calc |apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| * ‖W.pairKernel g (evenSigForm g o i) p.2 p.2‖
        ≤ |apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| *
          (C * Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (abs_nonneg _)
          rw [← hρ i]
          rfl
      _ = C * (|apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| *
          Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by ring
      _ ≤ C * m i := mul_le_mul_of_nonneg_left h2 hC0
  · refine Summable.of_norm_bounded (hm.mul_left C) fun i => ?_
    rw [W.norm_modeKernelTerm]
    have h1 := hC (evenSigForm g o i) p.2 p.2
    have h2 := (hdom i t le_rfl ht1 p.1 p.1 p.2 p.2 hp hp).2.1
    calc |apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| *
          ‖W.pairKernel g (evenSigForm g o i) p.2 p.2‖
        ≤ |apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| *
          (C * Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (abs_nonneg _)
          rw [← hρ i]
          rfl
      _ = C * (|apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| *
          Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by ring
      _ ≤ C * m i := mul_le_mul_of_nonneg_left h2 hC0
  · refine Summable.of_norm_bounded (hm.mul_left C') fun i => ?_
    rw [W.norm_oddModeKernelTerm]
    have h1 := hC' (Collar.evenOddStar g o (evenSigForm g o i)) p.2 p.2
    have h2 := (hdom i t le_rfl ht1 p.1 p.1 p.2 p.2 hp hp).1
    calc |apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| *
          ‖W.oddPairKernel g (Collar.evenOddStar g o (evenSigForm g o i)) p.2 p.2‖
        ≤ |apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| *
          (C' * Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (abs_nonneg _)
          rw [← hρo i]
          rfl
      _ = C' * (|apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| *
          Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by ring
      _ ≤ C' * m i := mul_le_mul_of_nonneg_left h2 hC'0
  · refine Summable.of_norm_bounded (hm.mul_left C') fun i => ?_
    rw [W.norm_oddModeKernelTerm]
    have h1 := hC' (Collar.evenOddStar g o (evenSigForm g o i)) p.2 p.2
    have h2 := (hdom i t le_rfl ht1 p.1 p.1 p.2 p.2 hp hp).2.1
    calc |apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| *
          ‖W.oddPairKernel g (Collar.evenOddStar g o (evenSigForm g o i)) p.2 p.2‖
        ≤ |apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| *
          (C' * Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (abs_nonneg _)
          rw [← hρo i]
          rfl
      _ = C' * (|apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| *
          Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2)) := by ring
      _ ≤ C' * m i := mul_le_mul_of_nonneg_left h2 hC'0

/-- **The collar density is twice the B06 density** (the odd half equals the even half). -/
theorem collarDensity_eq {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {p : ℝ × M} (hp : 0 ≤ p.1) :
    collarDensity W g o t p = 2 * apsCylinderTraceDensity g o t p := by
  obtain ⟨s1, s2, s3, s4⟩ := summable_terms W g o ht ht1 hp
  have h1 := trace_modeKernelSeries W g _ _ p s1
  have h2 := trace_modeKernelSeries W g _ _ p s2
  have h3 := trace_oddModeKernelSeries W g _ _ p s3
  have h4 := trace_oddModeKernelSeries W g _ _ p s4
  have hs1 : Summable fun i => apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 *
      pairDensity g (evenSigForm g o i) p.2 := by
    have := (trCLM (Whitney.Data.EvenFibre W.n)).summable s1
    refine this.congr fun i => ?_
    exact trace_modeKernelTerm W g _ _ _
  have hs2 : Summable fun i => apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1 *
      pairDensity g (evenSigForm g o i) p.2 := by
    have := (trCLM (Whitney.Data.EvenFibre W.n)).summable s2
    refine this.congr fun i => ?_
    exact trace_modeKernelTerm W g _ _ _
  have hodd : ∀ i, oddPairDensity g (Collar.evenOddStar g o (evenSigForm g o i)) p.2 =
      pairDensity g (evenSigForm g o i) p.2 := fun i => oddPairDensity_evenOddStar g o _ _
  unfold collarDensity apsCylinderTraceDensity
  rw [map_sub, map_sub]
  unfold apsCylinderKernel apsCylinderKernelAdj apsCylinderKernelOdd apsCylinderKernelOddAdj
  rw [h1, h2, h3, h4]
  simp only [hodd]
  rw [← hs1.tsum_sub hs2, two_mul]
  congr 1
  · refine tsum_congr fun i => ?_
    rw [sub_mul]
    rfl
  · refine tsum_congr fun i => ?_
    rw [sub_mul]
    rfl

end Collar

section Limit

variable [T2Space M] [CompactSpace M] (o : ManifoldOrientation 𝓘(ℝ, E) M 3)

local instance instMeasM : MeasurableSpace M := borel M
local instance instBorelM : BorelSpace M := ⟨rfl⟩

/-- **Gaussian bound for the B06 density**, uniform in `y`: for `0 < t ≤ 1`, `u ≥ 0`,
`|D_t(u, y)| ≤ C (2 + 2/√(4πt)) (1/t)ⁿ e^{−u²/t}`. -/
theorem exists_density_bound : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ p : ℝ × M, 0 ≤ p.1 → |apsCylinderTraceDensity g o t p| ≤
      C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n * Real.exp (-(1 / t) * p.1 ^ 2) := by
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly g o
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, hσ0, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  obtain ⟨K, n, hK0, hS⟩ := exists_tsum_modePoly_heat_le (evenSigEigenvalue g o) hc hgap hσ0 hσ (q + 1)
  refine ⟨B * K, n, mul_nonneg hB hK0, fun t ht ht1 p hp => ?_⟩
  obtain ⟨hsum, hle⟩ := hS t ht ht1
  set a : ℝ := 2 + 2 / Real.sqrt (4 * Real.pi * t) with ha
  have ha0 : 0 ≤ a := by positivity
  set G : ℝ := Real.exp (-(1 / t) * p.1 ^ 2) with hG
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have hbound : ∀ i, ‖(apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
      apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1) * evenModeDensity g o i p.2‖ ≤
      B * a * G * ((evenSigEigenvalue g o i ^ 2 + 2) ^ (q + 1) *
        Real.exp (-(evenSigEigenvalue g o i ^ 2) * t)) := by
    intro i
    set l := evenSigEigenvalue g o i
    have h1 := abs_apsHeatKernel_sub_diag_le l ht hp
    have h2 := hρ i p.2
    have h3 := evenModeDensity_nonneg g o i p.2
    have hl : |l| ≤ l ^ 2 + 2 := by nlinarith [abs_nonneg l, sq_abs l]
    have hA1 : (1 : ℝ) ≤ l ^ 2 + 2 := by nlinarith [sq_nonneg l]
    have hE := (Real.exp_pos (-(l ^ 2) * t)).le
    have h4 : (2 * |l| + 2 / Real.sqrt (4 * Real.pi * t)) ≤ a * (l ^ 2 + 2) := by
      have : 0 ≤ 2 / Real.sqrt (4 * Real.pi * t) := by positivity
      rw [ha]; nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
    calc |apsHeatKernel l t p.1 p.1 - apsHeatKernelAdj l t p.1 p.1| * evenModeDensity g o i p.2
        ≤ ((2 * |l| + 2 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(l ^ 2) * t) * G) *
          (B * (l ^ 2 + 2) ^ q) := mul_le_mul h1 h2 h3 (by positivity)
      _ ≤ ((a * (l ^ 2 + 2)) * Real.exp (-(l ^ 2) * t) * G) * (B * (l ^ 2 + 2) ^ q) := by
          gcongr
      _ = B * a * G * ((l ^ 2 + 2) ^ (q + 1) * Real.exp (-(l ^ 2) * t)) := by ring
  have hHas := (hsum.hasSum).mul_left (B * a * G)
  have h := tsum_of_norm_bounded hHas hbound
  rw [Real.norm_eq_abs] at h
  unfold apsCylinderTraceDensity
  refine h.trans ?_
  calc B * a * G * ∑' i, (evenSigEigenvalue g o i ^ 2 + 2) ^ (q + 1) *
        Real.exp (-(evenSigEigenvalue g o i ^ 2) * t)
      ≤ B * a * G * (K * (1 / t) ^ n) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = B * K * a * (1 / t) ^ n * G := by ring

theorem ae_pos_fst : ∀ᵐ p ∂halfCylinderMeasure (I := 𝓘(ℝ, E)) g, (0 : ℝ) < p.1 := by
  have := riemannianVolumeMeasure_sigmaFinite (I := 𝓘(ℝ, E)) g
  exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_restrict_mem measurableSet_Ioi)

/-- `(1/t)ⁿ e^{−c/t} → 0` as `t → 0⁺`. -/
theorem tendsto_pow_inv_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => (1 / t) ^ n * Real.exp (-c * (1 / t))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => c * (1 / t)) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    simpa only [one_div] using this.const_mul_atTop hc
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1
  have h3 := h2.const_mul ((1 / c) ^ n)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [Function.comp_apply]
  rw [neg_mul, ← mul_assoc, ← mul_pow, ← mul_assoc, one_div_mul_cancel hc.ne', one_mul]

/-- **Cutoff removal**: the part of the B06 density away from the boundary does not contribute. -/
theorem tendsto_cutoff_zero {w : ℝ → ℝ} (hw1 : ∀ u, |w u| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hwδ : ∀ u, 0 < u → u ≤ δ → w u = 1) :
    Tendsto (fun t => ∫ p, (1 - w p.1) * apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g)
      (𝓝[>] 0) (𝓝 0) := by
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) g
  obtain ⟨C, n, hC0, hD⟩ := exists_density_bound g o
  set V := (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ with hV
  set Bd : ℝ → ℝ := fun t => 2 * C * 3 * (1 / t) ^ (n + 1) * Real.exp (-(δ ^ 2 / 2) * (1 / t)) *
    (Real.sqrt (Real.pi * 2) / 2) * V with hBd
  have hBd0 : Tendsto Bd (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_pow_inv_mul_exp (n + 1) (by positivity : 0 < δ ^ 2 / 2)).const_mul
      (2 * C * 3)
    have h' := (h.mul_const (Real.sqrt (Real.pi * 2) / 2)).mul_const V
    simp only [mul_zero, zero_mul] at h'
    refine h'.congr fun t => ?_
    rw [hBd]
    ring
  refine squeeze_zero_norm' ?_ hBd0
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have ht0 := ht.1
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  -- the dominating function
  set f : ℝ → ℝ := fun u => 2 * C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n *
    Real.exp (-(δ ^ 2 / 2) * (1 / t)) * Real.exp (-(1 / (2 * t)) * u ^ 2) with hf
  have hfi : Integrable f (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * t))).const_mul _).restrict
  have hFi : Integrable (fun p : ℝ × M => f p.1 * (1 : ℝ)) (halfCylinderMeasure g) :=
    hfi.mul_prod (integrable_const _)
  have hpt : ∀ᵐ p ∂halfCylinderMeasure (I := 𝓘(ℝ, E)) g,
      ‖(1 - w p.1) * apsCylinderTraceDensity g o t p‖ ≤ f p.1 * 1 := by
    filter_upwards [ae_pos_fst g] with p hp
    rw [mul_one, Real.norm_eq_abs, abs_mul]
    have hDp := hD t ht0 ht.2 p hp.le
    have hw : |1 - w p.1| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hw1 p.1])
    have hE : 0 ≤ Real.exp (-(1 / t) * p.1 ^ 2) := (Real.exp_pos _).le
    have hcoef : 0 ≤ C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n := by positivity
    by_cases hpδ : p.1 ≤ δ
    · rw [hwδ p.1 hp hpδ, sub_self, abs_zero, zero_mul]
      rw [hf]
      positivity
    · push Not at hpδ
      have hexp : Real.exp (-(1 / t) * p.1 ^ 2) ≤
          Real.exp (-(δ ^ 2 / 2) * (1 / t)) * Real.exp (-(1 / (2 * t)) * p.1 ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : δ ^ 2 ≤ p.1 ^ 2 := by nlinarith
        have h1t : 0 < 1 / t := by positivity
        have e : -(δ ^ 2 / 2) * (1 / t) + -(1 / (2 * t)) * p.1 ^ 2 =
            -(1 / t) * (δ ^ 2 / 2 + p.1 ^ 2 / 2) := by field_simp; ring
        rw [e]
        nlinarith
      calc |1 - w p.1| * |apsCylinderTraceDensity g o t p|
          ≤ 2 * (C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n *
            Real.exp (-(1 / t) * p.1 ^ 2)) :=
            mul_le_mul hw hDp (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n *
            (Real.exp (-(δ ^ 2 / 2) * (1 / t)) * Real.exp (-(1 / (2 * t)) * p.1 ^ 2))) := by
            gcongr
        _ = f p.1 := by rw [hf]; ring
  refine (norm_integral_le_of_norm_le hFi hpt).trans ?_
  rw [integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ))) f (fun _ : M => (1 : ℝ)),
    MeasureTheory.integral_const, smul_eq_mul, mul_one]
  have hint : ∫ u in Ioi (0 : ℝ), f u = 2 * C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) *
      (1 / t) ^ n * Real.exp (-(δ ^ 2 / 2) * (1 / t)) * (Real.sqrt (Real.pi / (1 / (2 * t))) / 2) := by
    rw [hf, MeasureTheory.integral_const_mul, integral_gaussian_Ioi]
  rw [hint, hBd]
  beta_reduce
  -- `(2 + 2/√(4πt)) √(2πt) ≤ 3 √(2π) · (1/t)` for `t ≤ 1`
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * t))) = Real.sqrt (Real.pi * 2) * Real.sqrt t := by
    rw [show Real.pi / (1 / (2 * t)) = (Real.pi * 2) * t by field_simp, Real.sqrt_mul (by positivity)]
  rw [hsqrt]
  have hkey : (2 + 2 / Real.sqrt (4 * Real.pi * t)) * Real.sqrt t ≤ 3 * (1 / t) := by
    have hpi : Real.sqrt (4 * Real.pi * t) = Real.sqrt (4 * Real.pi) * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    have h4pi : 2 ≤ Real.sqrt (4 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
    have hinv : (Real.sqrt (4 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
    have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith [ht.2]
    rw [hpi, add_mul, div_mul_eq_mul_div, mul_div_assoc,
      div_mul_cancel_right₀ hsq.ne', mul_comm]
    simp only [div_eq_mul_inv] at hinv h1t ⊢
    nlinarith
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hE0 : 0 ≤ Real.exp (-(δ ^ 2 / 2) * (1 / t)) := (Real.exp_pos _).le
  have hpow : (1 / t) ^ (n + 1) = (1 / t) ^ n * (1 / t) := pow_succ _ _
  rw [hpow]
  have hn0 : 0 ≤ (1 / t) ^ n := by positivity
  have hsp : 0 ≤ Real.sqrt (Real.pi * 2) := Real.sqrt_nonneg _
  calc 2 * C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n *
        Real.exp (-(δ ^ 2 / 2) * (1 / t)) * (Real.sqrt (Real.pi * 2) * Real.sqrt t / 2) * V
      = 2 * C * ((2 + 2 / Real.sqrt (4 * Real.pi * t)) * Real.sqrt t) * (1 / t) ^ n *
        Real.exp (-(δ ^ 2 / 2) * (1 / t)) * (Real.sqrt (Real.pi * 2) / 2) * V := by ring
    _ ≤ 2 * C * (3 * (1 / t)) * (1 / t) ^ n *
        Real.exp (-(δ ^ 2 / 2) * (1 / t)) * (Real.sqrt (Real.pi * 2) / 2) * V := by gcongr
    _ = _ := by ring

/-- Summability of the B06 density series on the diagonal, for `0 < t ≤ 1`, `u ≥ 0`. -/
theorem summable_density {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {p : ℝ × M} (hp : 0 ≤ p.1) :
    Summable fun i => (apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
      apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1) * evenModeDensity g o i p.2 := by
  obtain ⟨m, hm, hm0, hdom⟩ := exists_apsMode_uniform_le g o ht ht1
  refine Summable.of_norm_bounded (hm.mul_left 2) fun i => ?_
  have h1 := (hdom i t le_rfl ht1 p.1 p.1 p.2 p.2 hp hp).1
  have h2 := (hdom i t le_rfl ht1 p.1 p.1 p.2 p.2 hp hp).2.1
  have hρ := evenModeDensity_nonneg g o i p.2
  have hsq : Real.sqrt (evenModeDensity g o i p.2 * evenModeDensity g o i p.2) =
      evenModeDensity g o i p.2 := Real.sqrt_mul_self hρ
  rw [hsq] at h1 h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
  calc |apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
        apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1| * evenModeDensity g o i p.2
      ≤ (|apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1| +
        |apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1|) * evenModeDensity g o i p.2 :=
        mul_le_mul_of_nonneg_right (abs_sub _ _) hρ
    _ ≤ 2 * m i := by linarith

/-- The B06 density is integrable on the half-cylinder for `0 < t ≤ 1`. -/
theorem integrable_density {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Integrable (apsCylinderTraceDensity g o t) (halfCylinderMeasure g) := by
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) g
  have hcount : Countable (evenSigIdx g o) := by
    have h := (evenSigEigenvalue_spec g o).2.2.1
    have hU : (Set.univ : Set (evenSigIdx g o)) =
        ⋃ n : ℕ, {i | |evenSigEigenvalue g o i| ≤ n} := by
      ext i
      simp only [mem_univ, mem_iUnion, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge (|evenSigEigenvalue g o i|)
      exact ⟨n, hn⟩
    have hc : (Set.univ : Set (evenSigIdx g o)).Countable := by
      rw [hU]
      exact countable_iUnion fun n => (h n).countable
    exact Set.countable_univ_iff.mp hc
  obtain ⟨C, n, hC0, hD⟩ := exists_density_bound g o
  have hm : AEStronglyMeasurable (apsCylinderTraceDensity g o t) (halfCylinderMeasure g) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset (evenSigIdx g o))))
      (f := fun s p => ∑ i ∈ s, (apsHeatKernel (evenSigEigenvalue g o i) t p.1 p.1 -
        apsHeatKernelAdj (evenSigEigenvalue g o i) t p.1 p.1) * evenModeDensity g o i p.2)
      (fun s => ?_) ?_
    · exact (continuous_finsetSum _ fun i _ =>
        ((continuous_apsHeatKernel_sub_diag _ ht).comp continuous_fst).mul
          ((continuous_evenModeDensity g o i).comp continuous_snd)).aestronglyMeasurable
    · filter_upwards [ae_pos_fst g] with p hp
      exact (summable_density g o ht ht1 hp.le).hasSum
  have hfi : Integrable (fun u : ℝ => C * (2 + 2 / Real.sqrt (4 * Real.pi * t)) * (1 / t) ^ n *
      Real.exp (-(1 / t) * u ^ 2)) (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / t)).const_mul _).restrict
  refine Integrable.mono' (hfi.mul_prod (integrable_const (1 : ℝ))) hm ?_
  filter_upwards [ae_pos_fst g] with p hp
  rw [Real.norm_eq_abs, mul_one]
  exact hD t ht ht1 p hp.le

/-- **(A4-coll): the collar diagonal limit.** For a measurable cutoff `w` with `|w| ≤ 1` and `w = 1` on
`(0, δ]`, `∫ w · collarDensity_t → −2 η̄_ev(Y)` as `t → 0⁺`. -/
theorem tendsto_integral_collarDensity {w : ℝ → ℝ} (hwm : Measurable w) (hw1 : ∀ u, |w u| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hwδ : ∀ u, 0 < u → u ≤ δ → w u = 1) :
    Tendsto (fun t => ((∫ p, w p.1 * collarDensity W g o t p ∂halfCylinderMeasure g : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-2 * reducedEtaEven g o)) := by
  have hB06 := tendsto_integral_apsCylinderTraceDensity' g o
  have hcut := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_cutoff_zero g o hw1 hδ hwδ)
  rw [Complex.ofReal_zero] at hcut
  have hlim := (hB06.sub hcut).const_mul 2
  rw [sub_zero, mul_neg, ← neg_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hDi := integrable_density g o ht.1 ht.2
  have hcuti : Integrable (fun p : ℝ × M => (1 - w p.1) * apsCylinderTraceDensity g o t p)
      (halfCylinderMeasure g) := by
    refine Integrable.mono' (hDi.norm.const_mul 2)
      ((((measurable_const.sub hwm).comp measurable_fst).aestronglyMeasurable).mul
        hDi.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hw : |1 - w p.1| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hw1 p.1])
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have e : ∫ p, w p.1 * collarDensity W g o t p ∂halfCylinderMeasure g =
      2 * ((∫ p, apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g) -
        ∫ p, (1 - w p.1) * apsCylinderTraceDensity g o t p ∂halfCylinderMeasure g) := by
    rw [← integral_sub hDi hcuti, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_fst g] with p hp
    rw [collarDensity_eq W g o ht.1 ht.2 hp.le]
    ring
  simp only [Function.comp_apply]
  rw [e]
  push_cast
  ring

end Limit

end CollarLimit

end IndexTheory
