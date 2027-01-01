/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback

/-! # Smooth comparison density from local mass -/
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

/-- The physical density is smooth only on the open set. Normalize
one smooth positive replacement with a simultaneous bound on the compact set. -/
def nativeSupportDensityContract (μ : Measure M) : Prop :=
  IsProbabilityMeasure μ →
  ∀ (p K b : ℝ) (f : M → ℝ) (V S : Set M),
    1 < p → b ∈ Ioc (0 : ℝ) 1 → (∀ x, 0 ≤ f x) →
    MemLp f (ENNReal.ofReal p) μ → lpNorm f (ENNReal.ofReal p) μ ≤ K →
    IsOpen V → IsCompact S → S ⊆ V → ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f V →
    (∫ x in V, f x ∂μ) ≤ b →
    ∃ F : Sc, (∀ x, 0 < F x) ∧ (∫ x, F x ∂μ) = 1 ∧
      (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ (1 + K) / b ∧ ∀ x ∈ S, f x ≤ 2 * b * F x

private lemma density_patch {V S : Set M} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f V) :
    ∃ w : Sc, (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ V.indicator f x) ∧ ∀ x ∈ S, w x = f x := by
  have hd : Disjoint Vᶜ S := disjoint_left.mpr fun _ hx hy => hx (hSV hy)
  obtain ⟨χ, hzero, hone, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    II hV.isClosed_compl hS.isClosed hd (n := (⊤ : ℕ∞))
  have hw : ContMDiff II 𝓘(ℝ, ℝ) ∞ (fun x => χ x * f x) := by
    intro x
    by_cases hx : x ∈ V
    · exact (χ.contMDiff x).mul (hs.contMDiffAt (hV.mem_nhds hx))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show x ∈ Vᶜ from hx))] with y hy
      exact (congrArg (fun r => r * f y) hy).trans (zero_mul _)
  refine ⟨⟨_, hw⟩, fun x => mul_nonneg (hχ x).1 (hf x), ?_, ?_⟩
  · intro x
    change χ x * f x ≤ _
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (hf x) (hχ x).2
    · rw [indicator_of_notMem hx, hzero.self_of_nhdsSet x hx, zero_mul]
  · intro x hx
    change χ x * f x = f x
    rw [hone.self_of_nhdsSet x hx, one_mul]

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma density_norm {μ : Measure M} [IsProbabilityMeasure μ]
    {p b K Z : ℝ} (hp : 1 < p) (hb : b ∈ Ioc (0 : ℝ) 1) (hZ : b ≤ Z)
    {w : M → ℝ} (hw : lpNorm w (ENNReal.ofReal p) μ ≤ K)
    {F : M → ℝ} (hF : Continuous F) (hf : ∀ x, 0 < F x)
    (he : ∀ x, F x = Z⁻¹ * (b + w x)) :
    (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ (1 + K) / b := by
  let r := ENNReal.ofReal p
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hr : 1 ≤ r := by simpa [r] using ENNReal.ofReal_le_ofReal hp.le
  have h0 := zero_lt_one.trans_le hr
  have h1 : lpNorm (fun _ : M => b) r μ = b := by
    rw [lpNorm_const' h0.ne' ENNReal.ofReal_ne_top]
    simp [Real.norm_of_nonneg hb.1.le]
  have h2 := lpNorm_add_le (g := w) (μ := μ) (memLp_const b) hr
  rw [h1] at h2
  have h3 : lpNorm F r μ ≤ (1 + K) / b := by
    have heq : F = Z⁻¹ • ((fun _ : M => b) + w) := funext he
    have hz := hb.1.trans_le hZ
    rw [heq, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr hz.le),
      inv_mul_eq_div]
    exact div_le_div₀ (add_nonneg zero_le_one (lpNorm_nonneg.trans hw))
      (h2.trans (add_le_add hb.2 hw)) hb.1 hZ
  rw [lpNorm_eq_integral_norm_rpow_toReal h0.ne' ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable] at h3
  simpa only [r, ENNReal.toReal_ofReal hp₀.le, Real.norm_of_nonneg (hf _).le, one_div] using h3

/-- Normalize b plus the smooth localized density. The normalizing
factor belongs to [b,2b] and the same F works on all of S. -/
theorem native_support_density (μ : Measure M) :
    nativeSupportDensityContract (E := E) μ := by
  intro hμ p K b f V S hp hb hf hmem hK hV hS hSV hs hmass
  obtain ⟨w, hw, hle, heq⟩ := density_patch hV hS hSV hf hs
  have hr : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hi : Integrable w μ := memLp_one_iff_integrable.mp
    (w.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hwK : lpNorm w (ENNReal.ofReal p) μ ≤ K := by
    refine (lpNorm_mono_real hmem ?_).trans hK
    intro x
    rw [Real.norm_of_nonneg (hw x)]
    apply (hle x).trans
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact hf x
  have hm : (∫ x, w x ∂μ) ≤ b := by
    rw [← integral_indicator hV.measurableSet] at hmass
    exact (integral_mono hi ((hmem.integrable hr).indicator hV.measurableSet) hle).trans hmass
  let Z := b + ∫ x, w x ∂μ
  have hZ : b ≤ Z := le_add_of_nonneg_right (integral_nonneg hw)
  have hzp := hb.1.trans_le hZ
  let F : Sc := ⟨fun x => Z⁻¹ * (b + w x),
    contMDiff_const.mul (contMDiff_const.add w.contMDiff)⟩
  have hF (x : M) : 0 < F x :=
    mul_pos (inv_pos.mpr hzp) (add_pos_of_pos_of_nonneg hb.1 (hw x))
  refine ⟨F, hF, ?_, density_norm hp hb hZ hwK F.contMDiff.continuous hF (fun _ => rfl), ?_⟩
  · change (∫ x, Z⁻¹ * (b + w x) ∂μ) = 1
    rw [integral_const_mul, integral_add (integrable_const b) hi, integral_const]
    simpa only [probReal_univ, one_smul] using inv_mul_cancel₀ hzp.ne'
  · intro x hx
    have he : Z * F x = b + w x := mul_inv_cancel_left₀ hzp.ne' _
    rw [← heq x hx]
    exact (le_add_of_nonneg_left hb.1.le).trans
      (he.symm.le.trans (mul_le_mul_of_nonneg_right (by unfold Z; linarith) (hF x).le))

end DifferentialGeometry.PDE.RicciFlow
end
