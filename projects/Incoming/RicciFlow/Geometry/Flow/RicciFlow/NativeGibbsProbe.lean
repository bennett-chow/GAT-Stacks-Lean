/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoleEntropy

/-! # Local geometric tests for the regular entropy bound -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- A compact test at one proper source. Its scale, support and rate
are local. Only A and D₀ will have to be common to all regular poles. -/
def nativeEntropyProbe {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (s T : ℝ) (p : M) (A D₀ : ℝ) : Prop :=
  let g := S.family.metric
  let μ := riemannianVolumeMeasure I M (g s)
  let m : ℝ := Module.finrank ℝ E
  let q := T - s
  ∃ (h : Sc) (c L : ℝ), HasCompactSupport h ∧ (∀ x, h x ∈ Icc 0 1) ∧ h p = 1 ∧
    0 < c ∧ 0 ≤ L ∧ c * L ≤ D₀ ∧
    (∀ t ∈ Ioo s T, ∀ x, -L ≤ ΔG (g t) h x) ∧
    (∫ x, Real.exp (-(m / 2) * Real.log q - c / q * (1 - h x)) ∂μ) ≤ A

/-- The Gibbs inequality and the actual terminal bump lower bound. -/
def nativeGibbsProbeContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (s T : ℝ) (p : M) (A D₀ : ℝ), s < T →
    let μ := riemannianVolumeMeasure I M (S.family.metric s)
    let m : ℝ := Module.finrank ℝ E
    IsFiniteMeasure μ → ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (K : ℝ),
    ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x ∧ ρ x ≤ K) →
    let ν := nativeRowMeasure μ k
    nativeBumpBound S s T p ν → nativeEntropyProbe S s T p A D₀ →
      -(∫ x, Real.log (ρ x) ∂ν) - m / 2 * Real.log (T - s) ≤ A - 1 + D₀

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction
open private entropy_integrable from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private lemma gibbs_point {y : ℝ} (hy : 0 < y) (v : ℝ) :
    y * v ≤ Real.exp v - y + y * Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos v) hy)
  rw [Real.log_div (Real.exp_pos v).ne' hy.ne', Real.log_exp] at h
  have hm := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at hm
  linarith only [hm]

private lemma gibbs_integral {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (k : Lp ℝ 2 μ) {ρ : U → ℝ} (he : ρ =ᵐ[μ] k) (hp : ∀ x, 0 < ρ x)
    (hi : Integrable (fun x => ρ x * Real.log (ρ x)) μ)
    (v : U → ℝ) (hv : Integrable v (nativeRowMeasure μ k))
    (hw : Integrable (fun x => Real.exp (v x)) μ) [IsProbabilityMeasure (nativeRowMeasure μ k)] :
    (∫ x, v x ∂nativeRowMeasure μ k) ≤ (∫ x, Real.exp (v x) ∂μ) - 1 +
      ∫ x, Real.log (ρ x) ∂nativeRowMeasure μ k := by
  obtain ⟨h₀, heq⟩ := fisher_reweight μ k he hp v
  obtain ⟨h₁, hm⟩ := fisher_reweight μ k he hp (fun _ => (1 : ℝ))
  have hρ : Integrable ρ μ := by simpa only [mul_one] using h₁.mp (integrable_const 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hm
  have h := integral_mono (h₀.mp hv) ((hw.sub hρ).add hi) (fun x => gibbs_point (hp x) (v x))
  rw [integral_add' (hw.sub hρ) hi, integral_sub' hw hρ, ← hm] at h
  rw [heq, (fisher_reweight μ k he hp (fun x => Real.log (ρ x))).2]
  exact h

/-- A finite upper bound is enough, so exact Gaussian asymptotics are unnecessary. -/
theorem native_gibbs_probe {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeGibbsProbeContract S := by
  intro s T p A D₀ hs μ m hμ k ρ K he hk ν hb hprobe
  let : IsFiniteMeasure μ := hμ
  let : IsProbabilityMeasure ν := hb.1
  obtain ⟨h, c, L, hc, hn, hp, hpos, hL, hD, hΔ, hw⟩ := hprobe
  let q := T - s
  let B := -(m / 2) * Real.log q
  let v := fun x => B - c / q * (1 - h x)
  have hq : 0 < q := sub_pos.mpr hs
  have hm (x) : 0 ≤ c / q * (1 - h x) :=
    mul_nonneg (div_pos hpos hq).le (sub_nonneg.mpr (hn x).2)
  have hcont : Continuous v :=
    continuous_const.sub (continuous_const.mul (continuous_const.sub h.contMDiff.continuous))
  have hi : Integrable (fun x => Real.exp (v x)) μ := by
    refine (integrable_const (Real.exp B)).mono' hcont.rexp.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (hm x))
  have hh : Integrable h ν := by
    refine (integrable_const (1 : ℝ)).mono' h.contMDiff.continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x).1]
    exact (hn x).2
  have h₁ : Integrable (fun x => 1 - h x) ν := (integrable_const _).sub hh
  have hv : Integrable v ν := (integrable_const _).sub (h₁.const_mul _)
  have hρ := entropy_integrable (μ := μ) ρ (fun x => (hk x).1) (fun x => (hk x).2)
  have hg := gibbs_integral μ k he (fun x => (hk x).1) hρ v hv hi
  have heq : (∫ x, v x ∂ν) = B - c / q * (1 - ∫ x, h x ∂ν) := by
    unfold v
    rw [integral_sub (integrable_const B) (h₁.const_mul _), integral_const_mul (c / q),
      integral_sub (integrable_const _) hh, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
  have ht := hb.2 h hc hn L hL hΔ
  rw [hp] at ht
  have htest : 1 - ∫ x, h x ∂ν ≤ L * q := by
    change 1 - L * q ≤ ∫ x, h x ∂ν at ht
    linarith only [ht]
  have ht' := mul_le_mul_of_nonneg_left htest (div_pos hpos hq).le
  rw [show c / q * (L * q) = c * L by field_simp] at ht'
  change (∫ x, Real.exp (v x) ∂μ) ≤ A at hw
  change (∫ x, v x ∂ν) ≤ _ - 1 + (∫ x, Real.log (ρ x) ∂ν) at hg
  change -(∫ x, Real.log (ρ x) ∂ν) - m / 2 * Real.log q ≤ _
  unfold B at heq
  linarith only [hg, hw, heq, ht', hD]

end DifferentialGeometry.PDE.RicciFlow
end
