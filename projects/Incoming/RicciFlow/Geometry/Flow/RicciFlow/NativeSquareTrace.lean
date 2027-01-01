/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareDensity

/-! # A variable trace gain for the physical square -/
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)

/-- For each compact set, choose the thickening small enough
before choosing the auxiliary potential or relative weight. -/
def nativeSquareTraceContract (g : SmoothRiemannianMetric II M)
    (η : DifferentialForm II M 2) : Prop :=
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let α := ComplexManifold.canonicalFundamentalForm g
  let n : ℝ := Module.finrank ℂ E
  CanonicalKahlerPotential.IsKahler g → IsReal11 η → (∀ x, PosAt η x) → 0 < n →
  ∀ K : Set M, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Y : C^∞⟮II, M; ℝ⟯,
    let β := α + ε • η - manifoldDdc J Y Y.contMDiff
    ∀ x ∈ K, PosAt β x → ∀ d R : ℝ, 0 < d → 0 ≤ R →
      d * R * volumeRatio α η x ≤ volumeRatio β η x →
      2 * n * d ^ (1 / n) * R ^ (1 / n) ≤ -ΔG g Y x + 2 * (n + 1)

open ComplexManifold
open private support_trace_eq from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportGain
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

private lemma square_trace_arithmetic {n d R A B t ε D : ℝ} (hn : 0 < n)
    (hd : 0 < d) (hR : 0 ≤ R) (hA : 0 < A) (ht : ε * t ≤ 1)
    (hv : d * R * A ≤ B)
    (ha : n * (B / A) ^ n⁻¹ ≤ n + ε * t - D / 2) :
    2 * n * d ^ (1 / n) * R ^ (1 / n) ≤ -D + 2 * (n + 1) := by
  have hu : d * R ≤ B / A := (le_div_iff₀ hA).mpr hv
  have hx := Real.rpow_le_rpow (mul_nonneg hd.le hR) hu (by positivity : 0 ≤ 1 / n)
  rw [Real.mul_rpow hd.le hR] at hx
  rw [← one_div n] at ha
  linarith only [ht, ha, mul_le_mul_of_nonneg_left hx hn.le]

omit [SigmaCompactSpace M] in
/-- Bound just the background trace on this compact set. The
coefficient d and pointwise weight R may be chosen afterwards. -/
theorem native_square_trace (g : SmoothRiemannianMetric II M)
    (η : DifferentialForm II M 2) : nativeSquareTraceContract g η := by
  unfold nativeSquareTraceContract
  intro J α n hg hη hηp hn K hK
  obtain ⟨hg, hc⟩ := hg
  have hα : IsReal11 α := by
    intro x v w
    dsimp only [α]
    rw [canonicalFundamentalForm_apply g hg, canonicalFundamentalForm_apply g hg, hg]
  have hap : ∀ x, PosAt α x := by
    intro x v hv
    dsimp only [α]
    rw [canonicalFundamentalForm_apply g hg, hg]
    exact g.pos x v hv
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (MixedTrace.contMDiff_complexTrace g η).continuous.continuousOn
  have ht : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hu.mul_const C
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)] with ε hε he
  intro Y β x hx hβp d R hd₀ hR hv
  have hd := isReal11_manifoldDdc Y.contMDiff
  have hβ : IsReal11 β := isReal11_sub (isReal11_add hα (isReal11_smul ε hη)) hd
  have ha := (form_trace_volume E M α β η η x hα hβ hη hη (hap x) hβp (hηp x)).2.2
  have hs := ((pointwise_scaling E M α α α x 1 zero_lt_one).2.2 hα (hap x)).2
  have hdd : DifferentialForm.exteriorDerivative (canonicalDC Y) =
      manifoldDdc JJ Y Y.contMDiff := by
    unfold manifoldDdc
    rw [eq_manifoldDc_of_apply JJ Y.contMDiff (canonicalDC_apply Y)]
  dsimp only [β] at ha
  rw [relTrace_sub, relTrace_add, relTrace_smul, hs, support_trace_eq g hg η hη,
    support_trace_eq g hg _ hd] at ha
  have hΔ : laplacian (LeviCivita g) g Y x = ΔG g Y x := laplacian_levi_eq g Y.contMDiff x
  rw [← hΔ]
  apply square_trace_arithmetic hn hd₀ hR (volumeRatio_pos hα (hap x) hη (hηp x))
    (t := MixedTrace.complexTrace g η x) (ε := ε) _ hv
  · rw [covariantLaplacian_canonicalDC g hg hc Y x, hdd, mul_div_cancel_left₀ _ two_ne_zero]
    exact ha
  · change 0 < ε at hε
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x hx)) hε.le).trans he.le

end DifferentialGeometry.PDE.RicciFlow
end
