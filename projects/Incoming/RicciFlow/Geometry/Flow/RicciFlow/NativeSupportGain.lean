/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
import RicciFlow.Geometry.Flow.RicciFlow.NativePicone

/-! # Laplacian gain on the compact support -/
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

/-- For all sufficiently small thickenings at this one support,
a lower density ratio gives a uniform gain in the physical Laplacian. -/
def nativeSupportGainContract (g : SmoothRiemannianMetric II M)
    (η : DifferentialForm II M 2) : Prop :=
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let α := ComplexManifold.canonicalFundamentalForm g
  let n : ℝ := Module.finrank ℂ E
  CanonicalKahlerPotential.IsKahler g → IsReal11 η → (∀ x, PosAt η x) → 0 < n →
  ∀ (b δ : ℝ), 0 < b → 0 < δ → b ^ (1 / n) ≤ δ ^ (1 / n) / 2 →
  ∀ K : Set M, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Y : C^∞⟮II, M; ℝ⟯,
    let β := α + ε • η - manifoldDdc J Y Y.contMDiff
    ∀ x ∈ K, PosAt β x → δ * volumeRatio α η x ≤ b * volumeRatio β η x →
      n * δ ^ (1 / n) / 2 ≤ b ^ (1 / n) * (-laplacian (LeviCivita g) g Y x)

open ComplexManifold
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma support_trace_eq (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahler.Hermitian g)
    (η : DifferentialForm II M 2) (hη : IsReal11 η) (x : M) :
    relTrace (canonicalFundamentalForm g) η x = MixedTrace.complexTrace g η x := by
  let e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x) := Module.finBasis ℝ E
  have he : twistedGram (canonicalFundamentalForm g) x = MixedTrace.metricGram g x e := by
    ext i j
    change canonicalFundamentalForm g x ![e i, JJ x (e j)] = g.inner x (e i) (e j)
    rw [canonicalFundamentalForm_apply g hg, hg]
  rw [MixedTrace.complexTrace_eq_inverseGram g η hη x e, relTrace, he]
  rfl

private lemma support_gain_arithmetic {n b δ A B t ε D : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hsmall : b ^ (1 / n) ≤ δ ^ (1 / n) / 2)
    (hthin : b ^ (1 / n) * ε * t ≤ n * δ ^ (1 / n) / 4)
    (hvol : δ * A ≤ b * B)
    (hAM : n * (B / A) ^ n⁻¹ ≤ n + ε * t - D / 2) :
    n * δ ^ (1 / n) / 2 ≤ b ^ (1 / n) * (-D) := by
  have hv : δ ≤ b * (B / A) := by rw [← mul_div_assoc]; exact (le_div_iff₀ hA).2 hvol
  have hr := Real.rpow_le_rpow hδ.le hv (show 0 ≤ 1 / n by positivity)
  rw [Real.mul_rpow hb.le (div_nonneg hB.le hA.le)] at hr
  rw [← one_div n] at hAM
  linarith only [mul_le_mul_of_nonneg_left hr hn.le,
    mul_le_mul_of_nonneg_left hAM (show 0 ≤ b ^ (1 / n) by positivity),
    mul_le_mul_of_nonneg_left hsmall hn.le, hthin]

omit [SigmaCompactSpace M] in
/-- Absorb the trace of the background on this support before
choosing the potential. The resulting constant does not depend on the support. -/
theorem native_support_gain (g : SmoothRiemannianMetric II M)
    (η : DifferentialForm II M 2) : nativeSupportGainContract g η := by
  unfold nativeSupportGainContract
  intro J α n hg hη hηp hn b δ hb hδ hsmall K hK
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
  have ht : Tendsto (fun ε : ℝ => b ^ (1 / n) * ε * C) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hu.const_mul (b ^ (1 / n))).mul_const C
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds (show 0 < n * δ ^ (1 / n) / 4 by positivity))] with ε hε he
  intro Y β x hx hβp hv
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
  apply support_gain_arithmetic hn hb hδ (volumeRatio_pos hα (hap x) hη (hηp x))
    (volumeRatio_pos hβ hβp hη (hηp x)) hsmall (t := MixedTrace.complexTrace g η x)
    (ε := ε) _ hv
  · rw [covariantLaplacian_canonicalDC g hg hc Y x, hdd, mul_div_cancel_left₀ _ two_ne_zero]
    exact ha
  · change 0 < ε at hε
    exact le_trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hC x hx)) (by positivity)) (le_of_lt he)

end DifferentialGeometry.PDE.RicciFlow
end
