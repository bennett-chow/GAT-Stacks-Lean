/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensitySmoothness
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.FunctionExtension
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic


/-!
# Smooth normalized density and compactly supported weighted scalar tests

Normalization is a constant Haar factor. Dividing a compact scalar test by the
positive density on a smooth parametrization source therefore gives a smooth
compact test on the original manifold, with exactly transported support.
-/
noncomputable section
open Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The orthonormal volume density has the regularity of the derivative of the
parametrization on any open subset of its source. -/
theorem contDiffOn_orthonormalParamDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1) (b : OrthonormalBasis ι ℝ E)
    {n : ℕ∞} {s : Set E} (hs : IsOpen s) (hsource : s ⊆ Ψ.source)
    (hΨ : ContMDiffOn 𝓘(ℝ, E) I ((n : ℕ∞ω) + 1) Ψ s) :
    ContDiffOn ℝ n (orthonormalParamDensity g Ψ b) s := by
  have h := contDiffOn_paramDensity g Ψ hs hsource hΨ
  have hc := (contDiffOn_const (c :=
    (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ))).mul h
  exact hc.congr fun z _ => (modelHaarScalarFactor_mul_paramDensity g Ψ b z).symm

variable [T2Space M]

/-- Dividing a compact scalar test by the actual positive Jacobian and moving
it through the inverse chart gives a smooth test with exactly the image support. -/
theorem exists_compact_parametric_density_weight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (b : OrthonormalBasis ι ℝ E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Ψ.source) :
    ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧ HasCompactSupport h ∧
      (∀ z ∈ Ψ.source, h (Ψ z) = φ z / orthonormalParamDensity g Ψ b z) ∧
      tsupport h = Ψ '' tsupport φ ∧
      tsupport h ⊆ Ψ.target ∧ EqOn h 0 Ψ.targetᶜ := by
  let k : E → ℝ := fun z => φ z / orthonormalParamDensity g Ψ b z
  have hJ : ContDiffOn ℝ ∞ (orthonormalParamDensity g Ψ b) Ψ.source := by
    exact contDiffOn_orthonormalParamDensity g (Ψ.ofLE (by norm_num)) b
      Ψ.open_source (Subset.refl _) (by simpa using Ψ.contMDiffOn)
  have hpos (z : E) (hz : z ∈ Ψ.source) :
      0 < orthonormalParamDensity g Ψ b z :=
    orthonormalParamDensity_pos g (Ψ.ofLE (by norm_num)) b hz
  have hk : ContDiffOn ℝ ∞ k Ψ.source :=
    hφ.contDiffOn.div hJ fun z hz => ne_of_gt (hpos z hz)
  have hsupport : Function.support k = Function.support φ := by
    ext z
    constructor
    · intro hz hzero
      exact hz (by simp only [k, hzero, zero_div])
    · intro hz
      exact div_ne_zero hz (ne_of_gt (hpos z (hsφ (subset_closure hz))))
  have htsupport : tsupport k = tsupport φ := congrArg closure hsupport
  have hkc : HasCompactSupport k := by
    change IsCompact (tsupport k)
    rw [htsupport]
    exact hcφ
  obtain ⟨h, hh, hhc, hval, hts, hsource, hzero⟩ :=
    Ψ.symm.exists_contMDiff_extension_of_hasCompactSupport
      (contMDiffOn_iff_contDiffOn.mpr hk) hkc (htsupport ▸ hsφ)
  refine ⟨h, hh, hhc, ?_, ?_, hsource, hzero⟩
  · intro z hz
    have heq := hval (Ψ.map_source hz)
    change h (Ψ z) = k (Ψ.symm (Ψ z)) at heq
    exact heq.trans (congrArg k (Ψ.left_inv hz))
  · change tsupport h = Ψ '' tsupport k at hts
    simpa only [htsupport] using hts

end DifferentialGeometry.Integral.Measure
end
