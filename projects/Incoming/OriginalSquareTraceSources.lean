/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareTrace
import OriginalSquareDensitySources

/-! # The physical support bound from a one-sided determinant -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- One normalized moment and a lower determinant with half the
target density give the original support bounds. All constants
precede the varying slice and its test. -/
def nativeSquareGeometricContract (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : Prop :=
  let n : ℝ := Module.finrank ℂ E
  ∀ (K C B δ : ℝ),
    0 < n → 0 ≤ K → 0 ≤ C → 0 ≤ B → 0 < δ →
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ (θ₀ : DifferentialForm II M 2) (g : SmoothRiemannianMetric II U),
  IsProbabilityMeasure μ →
  ∀ hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j,
  Function.Injective j → IsOpenMap j → (∀ x, Function.Injective (mfderiv II II j x)) →
  let θ := fun ε : ℝ => θ₀ + ε • h
  let P := fun a : DifferentialForm II M 2 =>
    DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) a
  let η := P h
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let J' := ComplexManifold.canonicalRealTangentJ (E := E) (M := U)
  let α := ComplexManifold.canonicalFundamentalForm g
  let Ω := fun ε (v : Sc) => θ ε + manifoldDdc J v v.contMDiff
  let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
  let good := fun ε (v : Sc) => normalized v ∧ ∀ x, PosAt (Ω ε v) x
  let ν := riemannianVolumeMeasure II U g
  ∀ (p q H ρ : ℝ) (L : ℝ → ℝ) (f : M → ℝ) (φ : C^∞⟮II, U; ℝ⟯),
    p.HolderConjugate q → (∀ x, |φ x| ≤ B) →
    CanonicalKahlerPotential.IsKahler g → α = P θ₀ + manifoldDdc J' φ φ.contMDiff →
    IsReal11 h → (∀ x, PosAt h x) →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ (2 * n * q) ∂μ) ^ (1 / q) ≤ C) →
    0 < ρ → (∀ x, 0 ≤ f x) → MemLp f (ENNReal.ofReal p) μ →
    lpNorm f (ENNReal.ofReal p) μ ≤ K → ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) →
    Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) →
    (∀ x, f (j x) = ρ * volumeRatio α η x) →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ IsReal11 (θ ε) ∧ (∀ x, PosAt (θ ε) x) ∧
      (∀ x, SemiposAt (H • h - θ ε) x) ∧
      (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
        ∃ v, good ε v ∧ ∀ x, L ε * G x / 2 ≤ volumeRatio (Ω ε v) h x) ∧
      2 * δ ≤ L ε * ρ) →
    nativeSupportSmall g (1 / (2 * n)) a c ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 / (2 * n) →
      nativeSupportAll g σ (max c ((min 1 a) ^ (-σ)))

private theorem square_holder {P R : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace R]
    {μ : Measure P} [IsProbabilityMeasure μ] {ν : Measure R} {j : R → P} (hj : Measurable j)
    {p q K : ℝ} {f : P → ℝ} (hpq : p.HolderConjugate q)
    (hf : ∀ x, 0 ≤ f x) (hi : MemLp f (ENNReal.ofReal p) μ)
    (hk : lpNorm f (ENNReal.ofReal p) μ ≤ K)
    (he : Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    {u : P → ℝ} (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ u x) :
    (∫ x, u (j x) ∂ν) ≤ K * (∫ y, u y ^ q ∂μ) ^ (1 / q) := by
  have ht : MemLp u (ENNReal.ofReal q) μ :=
    hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hf) (ae_of_all _ hu₀) hi ht
  have hp := zero_lt_one.trans hpq.lt
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hi.aestronglyMeasurable] at hk
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (hf _), ← one_div] at hk
  rw [← integral_map hj.aemeasurable hu.aestronglyMeasurable, he,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf _), smul_eq_mul]
  exact hh.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (hu₀ x) _) _))

private theorem square_moment {P R : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]
    {μ : Measure P} [IsProbabilityMeasure μ] {ν : Measure R} {j : R → P} (hj : Continuous j)
    {p q m B K C : ℝ} {f v : P → ℝ} {Y : R → ℝ} (hpq : p.HolderConjugate q)
    (hm : 0 < m) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hf : ∀ x, 0 ≤ f x) (hi : MemLp f (ENNReal.ofReal p) μ)
    (hk : lpNorm f (ENNReal.ofReal p) μ ≤ K)
    (he : Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hv : Continuous v) (hv₀ : ∀ x, 0 ≤ v x)
    (hC : (∫ y, v y ^ (m * q) ∂μ) ^ (1 / q) ≤ C)
    (hy : Continuous Y) (hy₀ : ∀ x, 1 ≤ Y x) (hbound : ∀ x, Y x ≤ B + v (j x)) :
    Integrable (fun x => Y x ^ m) ν ∧
    (∫ x, Y x ^ m ∂ν) ≤ 2 ^ m * (B ^ m * K + K * C) := by
  have hν : IsFiniteMeasure (Measure.map j ν) := by
    rw [he]
    exact isFiniteMeasure_withDensity_ofReal (hi.integrable (by
      simpa using ENNReal.ofReal_le_ofReal hpq.lt.le)).2
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_of_map hj.measurable.aemeasurable
  have hmass : (∫ _ : R, (1 : ℝ) ∂ν) ≤ K := by
    have h := square_holder hj.measurable hpq hf hi hk he
      (continuous_const (y := (1 : ℝ))) (fun _ => zero_le_one)
    simpa using h
  let u : P → ℝ := fun y => v y ^ m
  have hu : Continuous u := hv.rpow_const fun _ => Or.inr hm.le
  have hu₀ (y) : 0 ≤ u y := Real.rpow_nonneg (hv₀ y) _
  have hu' : (∫ x, u (j x) ∂ν) ≤ K * C := by
    apply (square_holder hj.measurable hpq hf hi hk he hu hu₀).trans
    apply mul_le_mul_of_nonneg_left _ hK
    simpa only [Real.rpow_mul (hv₀ _), u] using hC
  have hu₁ : Integrable u (Measure.map j ν) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hui : Integrable (fun x => u (j x)) ν := hu₁.comp_measurable hj.measurable
  have ha : Integrable (fun x => 2 ^ m * (B ^ m * 1 + u (j x))) ν :=
    (((integrable_const (1 : ℝ)).const_mul (B ^ m)).add hui).const_mul _
  have hb (x) : Y x ^ m ≤ 2 ^ m * (B ^ m * 1 + u (j x)) := by
    have hy' := zero_le_one.trans (hy₀ x)
    rw [mul_one]
    rcases le_total B (v (j x)) with h | h
    · have ht : Y x ≤ 2 * v (j x) := by linarith only [h, hbound x]
      refine (Real.rpow_le_rpow hy' ht hm.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (hv₀ _)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · have ht : Y x ≤ 2 * B := by linarith only [h, hbound x]
      refine (Real.rpow_le_rpow hy' ht hm.le).trans ?_
      rw [Real.mul_rpow (by norm_num) hB]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hu₀ _)) (by positivity)
  have hiy : Integrable (fun x => Y x ^ m) ν := ha.mono'
    (hy.rpow_const (fun _ => Or.inr hm.le)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hy₀ x)) m)]
      exact hb x)
  refine ⟨hiy, (integral_mono hiy ha hb).trans ?_⟩
  rw [integral_const_mul, integral_add ((integrable_const _).const_mul _) hui,
    integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) hu') (by positivity)

open private semipos_of_positive from OriginalDyadicComparisonSources

private lemma square_ratio {δ X L ρ Z a F : ℝ} (hX : 0 < X)
    (hL : 0 < L) (ha : 0 ≤ a) (hz : 0 ≤ Z) (hl : 2 * δ ≤ L * ρ)
    (hd : ρ * a * Z ≤ 2 * X * F) :
    δ / 2 * (Z / X) * a ≤ L * F / 2 := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg ha hz),
    mul_le_mul_of_nonneg_left hd hL.le]

/-- Use the same physical metric and reference density throughout.
Only a relative lower bound on the thickened volume is used. -/
theorem native_square_geometric (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : nativeSquareGeometricContract μ h j := by
  unfold nativeSquareGeometricContract
  intro n K C B δ hn hK hC hB hδ
  let γ := 2 * n * (δ / 2) ^ (1 / n)
  let D := 2 * (n + 1)
  let A := 2 ^ (2 * n) * ((1 + 2 * B) ^ (2 * n) * K + K * C)
  have hγ : 0 < γ := by unfold γ; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨a, c, ha, hc, hsmall⟩ := native_square_small n γ D A hn hγ hD hA
  refine ⟨a, c, ha, hc, ?_⟩
  intro θ₀ g hμ hj hinj hop hi θ P η J J' α Ω normalized good ν p q H ρ L f φ
    hpq hφ hg hα hh hhp hmom _ hf hmem hKf hs hmap hratio hthick
  have hj' := SchwarzPotential.contMDiff_real_of_complex hj
  obtain ⟨hη, hηp, htransfer⟩ := native_support_pullback θ₀ h g j hj hi hh hhp
  apply hsmall g
  intro z hz X hX
  obtain ⟨F, hF, hunit, hdom⟩ := native_square_reference (E := E) μ ν j f z hj.continuous
    hinj hop hf hmem.aemeasurable hs.continuousOn hmap z.contMDiff.continuous hz hX
  obtain ⟨ε, htrace, hp⟩ := ((native_square_trace g η hg hη hηp hn
    (tsupport z) hz).and hthick).exists
  obtain ⟨hL, _, _, hle, solve, hlow⟩ := hp
  obtain ⟨v, hv, hvol⟩ := solve F hF hunit
  have hvM := hmom v hv.1 (fun x => by
    have hd := semiposAt_add (hle x) (semipos_of_positive (hv.2 x))
    dsimp only [Ω] at hd
    rwa [← add_assoc, sub_add_cancel] at hd)
  let Y : C^∞⟮II, U; ℝ⟯ := ⟨fun x => 1 + B + φ x - v (j x),
    (contMDiff_const.add φ.contMDiff).sub (v.contMDiff.comp hj')⟩
  have hY (x : U) : 1 ≤ Y x := by
    change 1 ≤ 1 + B + φ x - v (j x)
    linarith only [(abs_le.mp (hφ x)).1, hv.1.1 (j x)]
  have hbound (x : U) : Y x ≤ 1 + 2 * B + -v (j x) := by
    change 1 + B + φ x - v (j x) ≤ _
    linarith only [(abs_le.mp (hφ x)).2]
  obtain ⟨hiY, hMY⟩ := square_moment hj.continuous hpq (m := 2 * n) (B := 1 + 2 * B)
    (by positivity) (by positivity) hK hf hmem hKf hmap v.contMDiff.continuous.neg
    (fun x => neg_nonneg.mpr (hv.1.1 x)) hvM Y.contMDiff.continuous hY hbound
  refine ⟨Y, hY, hiY, hMY, ?_⟩
  intro x hx
  obtain ⟨hp, he⟩ := (htransfer φ hα ε (1 + B) v Y (fun _ => rfl)).2 x (hv.2 _)
  apply htrace Y x hx hp (δ / 2) (z x ^ 2 / X) (by positivity) (by positivity)
  rw [he]
  have hloc := hdom x
  rw [hratio] at hloc
  exact (square_ratio hX hL (Real.sqrt_nonneg _) (sq_nonneg _) hlow hloc).trans (hvol _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_square_geometric))

end DifferentialGeometry.PDE.RicciFlow
end
