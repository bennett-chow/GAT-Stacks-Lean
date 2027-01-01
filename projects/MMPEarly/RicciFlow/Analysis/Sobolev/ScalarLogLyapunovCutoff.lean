/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Lyapunov exhaustions from weighted gradient energy

For a smooth proper scalar rho bounded below by one, ell=1+log(rho) is again
smooth, positive and proper. Its actual metric gradient energy is precisely
the weighted rho energy. This produces the native scalar cutoffs and transfers
uniform energy bounds to the same explicit ell across arbitrary metric families.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma log_geometry (rho : M → ℝ)
    (hrho : ContMDiff I 𝓘(ℝ) ∞ rho) (hpos : ∀ x, 1 ≤ rho x)
    (hproper : IsProperMap rho) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => 1 + Real.log (rho x)) ∧
      (∀ x, 1 ≤ 1 + Real.log (rho x)) ∧
      IsProperMap (fun x => 1 + Real.log (rho x)) := by
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => 1 + Real.log (rho x)) := by
    apply contMDiff_const.add
    intro x
    have hn : rho x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos x))
    exact (Real.contDiffAt_log.mpr hn).contMDiffAt.comp x (hrho x)
  refine ⟨hs, fun x => ?_, ?_⟩
  · have hp := Real.log_nonneg (hpos x)
    linarith
  · apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hs.continuous, ?_⟩
    intro K hK
    obtain ⟨A, hA⟩ := hK.bddAbove
    have hc := hproper.isCompact_preimage (isCompact_Icc (a := (1 : ℝ)) (b := Real.exp A))
    apply hc.of_isClosed_subset (hK.isClosed.preimage hs.continuous)
    intro x hx
    have hxA : 1 + Real.log (rho x) ≤ A := hA hx
    refine ⟨hpos x, (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (hpos x))).mp ?_⟩
    linarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma log_gradient (g : SmoothRiemannianMetric I M) (rho : M → ℝ)
    (hrho : ContMDiff I 𝓘(ℝ) ∞ rho) (hpos : ∀ x, 1 ≤ rho x) (x : M) :
    gradFun g (fun y => 1 + Real.log (rho y)) x = (rho x)⁻¹ • gradFun g rho x := by
  have hp : rho x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos x))
  have hd : HasDerivAt (fun y : ℝ => 1 + Real.log y) (rho x)⁻¹ (rho x) :=
    (Real.hasDerivAt_log hp).const_add 1
  rw [gradFun_comp g hd.differentiableAt (hrho.mdifferentiable (by simp) x), hd.deriv]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma log_energy_pointwise (g : SmoothRiemannianMetric I M) (rho : M → ℝ)
    (hrho : ContMDiff I 𝓘(ℝ) ∞ rho) (hpos : ∀ x, 1 ≤ rho x) (x : M) :
    g.inner x (gradFun g (fun y => 1 + Real.log (rho y)) x)
      (gradFun g (fun y => 1 + Real.log (rho y)) x) =
      (rho x)⁻¹ ^ 2 * g.inner x (gradFun g rho x) (gradFun g rho x) := by
  rw [log_gradient g rho hrho hpos]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- A positive proper smooth scalar with finite weighted physical gradient
energy gives the explicit logarithmic Lyapunov exhaustion, its exact native
energy identity, and the complete compact scalar cutoff construction. -/
theorem exists_log_lyapunov_cutoffs_of_weighted_energy
    (g : SmoothRiemannianMetric I M) (rho : M → ℝ)
    (hrho : ContMDiff I 𝓘(ℝ) ∞ rho) (hpos : ∀ x, 1 ≤ rho x)
    (hproper : IsProperMap rho)
    (hweighted : Integrable
      (fun x => (rho x)⁻¹ ^ 2 * g.inner x (gradFun g rho x) (gradFun g rho x))
      (riemannianVolumeMeasure I M g)) :
    let ell : M → ℝ := fun x => 1 + Real.log (rho x)
    ContMDiff I 𝓘(ℝ) ∞ ell ∧ (∀ x, 1 ≤ ell x) ∧ IsProperMap ell ∧
      (∀ x, gradFun g ell x = (rho x)⁻¹ • gradFun g rho x) ∧
      Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, g.inner x (gradFun g ell x) (gradFun g ell x)
        ∂riemannianVolumeMeasure I M g) =
        (∫ x, (rho x)⁻¹ ^ 2 * g.inner x (gradFun g rho x) (gradFun g rho x)
          ∂riemannianVolumeMeasure I M g) ∧
    ∃ (C : ℝ) (χ : ℕ → M → ℝ), 0 < C ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k) ∧
        (∀ x, χ k x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, ell x ≤ (k : ℝ) + 1 → χ k x = 1) ∧
        tsupport (χ k) ⊆ {x | ell x ≤ 2 * ((k : ℝ) + 1)} ∧
        Integrable (fun x => g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))
          (riemannianVolumeMeasure I M g) ∧
        MemLp (fun x => Real.sqrt (g.inner x (gradFun g (χ k) x)
          (gradFun g (χ k) x))) 2 (riemannianVolumeMeasure I M g) ∧
        (∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x)
          ∂riemannianVolumeMeasure I M g) ≤ C / ((k : ℝ) + 1) ^ 2 *
          ∫ x, (rho x)⁻¹ ^ 2 * g.inner x (gradFun g rho x) (gradFun g rho x)
            ∂riemannianVolumeMeasure I M g) ∧
      (∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
      Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x)
        ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let ell : M → ℝ := fun x => 1 + Real.log (rho x)
  obtain ⟨hs, hp, hpr⟩ := log_geometry rho hrho hpos hproper
  have hfun : (fun x => g.inner x (gradFun g ell x) (gradFun g ell x)) =
      (fun x => (rho x)⁻¹ ^ 2 * g.inner x (gradFun g rho x) (gradFun g rho x)) :=
    funext (log_energy_pointwise g rho hrho hpos)
  have hi : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g) := by rw [hfun]; exact hweighted
  have heq : (∫ x, g.inner x (gradFun g ell x) (gradFun g ell x)
      ∂riemannianVolumeMeasure I M g) =
      (∫ x, (rho x)⁻¹ ^ 2 * g.inner x (gradFun g rho x) (gradFun g rho x)
        ∂riemannianVolumeMeasure I M g) := by rw [hfun]
  obtain ⟨C, χ, hC, hk, hlim, he, hn⟩ :=
    exists_scalar_cutoffs_of_finite_energy_proper g ell hs hp hpr hi
  refine ⟨hs, hp, hpr, log_gradient g rho hrho hpos, hi, heq, C, χ, hC, ?_, hlim, he, hn⟩
  intro k
  obtain ⟨hsm, hc, hb, hplateau, hsupport, hiχ, hmχ, hEχ⟩ := hk k
  exact ⟨hsm, hc, hb, hplateau, hsupport, hiχ, hmχ, by simpa only [heq] using hEχ⟩

/-- The same explicit logarithmic exhaustion transfers a uniform weighted
physical gradient-energy bound to every selected metric, without choosing a
reference index or duplicating the uniform cutoff construction. -/
theorem log_lyapunov_uniform_energy_of_weighted_energy
    {T : Type*} (S : Set T) (g : T → SmoothRiemannianMetric I M)
    (rho : M → ℝ) (hrho : ContMDiff I 𝓘(ℝ) ∞ rho)
    (hpos : ∀ x, 1 ≤ rho x) (hproper : IsProperMap rho)
    (B : ℝ) (_hB : 0 ≤ B)
    (hweighted : ∀ t ∈ S, Integrable (fun x => (rho x)⁻¹ ^ 2 *
      (g t).inner x (gradFun (g t) rho x) (gradFun (g t) rho x))
      (riemannianVolumeMeasure I M (g t)))
    (hbound : ∀ t ∈ S, (∫ x, (rho x)⁻¹ ^ 2 *
      (g t).inner x (gradFun (g t) rho x) (gradFun (g t) rho x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ B) :
    let ell : M → ℝ := fun x => 1 + Real.log (rho x)
    ContMDiff I 𝓘(ℝ) ∞ ell ∧ (∀ x, 1 ≤ ell x) ∧ IsProperMap ell ∧
      (∀ t x, gradFun (g t) ell x = (rho x)⁻¹ • gradFun (g t) rho x) ∧
      ∀ t ∈ S, Integrable (fun x => (g t).inner x
        (gradFun (g t) ell x) (gradFun (g t) ell x))
        (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)
          ∂riemannianVolumeMeasure I M (g t)) =
          (∫ x, (rho x)⁻¹ ^ 2 * (g t).inner x
            (gradFun (g t) rho x) (gradFun (g t) rho x)
              ∂riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)
          ∂riemannianVolumeMeasure I M (g t)) ≤ B := by
  let ell : M → ℝ := fun x => 1 + Real.log (rho x)
  obtain ⟨hs, hp, hpr⟩ := log_geometry rho hrho hpos hproper
  refine ⟨hs, hp, hpr, fun t => log_gradient (g t) rho hrho hpos, ?_⟩
  intro t ht
  obtain ⟨_, _, _, _, hi, heq, _⟩ :=
    exists_log_lyapunov_cutoffs_of_weighted_energy (g t) rho hrho hpos hproper (hweighted t ht)
  exact ⟨hi, heq, heq.trans_le (hbound t ht)⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
