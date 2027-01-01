/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Global scalar Green identities from a finite-energy proper exhaustion

The physical metric gradient and Riemannian volume control all pairings.
The exhaustion supplies the literal sublevel cutoffs used in the compact
divergence theorem. No integrability of the raw scalar itself is needed.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma green_bounded_mul {μ : Measure M} {u v : M → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : Integrable v μ)
    {B : ℝ} (hb : ∀ x, |u x| ≤ B) : Integrable (fun x => u x * v x) μ := by
  apply (hv.norm.const_mul B).mono' (hu.mul hv.aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
    mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (v x))

private lemma green_pair_integrable (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hfgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))
      2 (riemannianVolumeMeasure I M g))
    (hhgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)))
      2 (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g h x))
      (riemannianVolumeMeasure I M g) := by
  have hc := TangentBundle.continuous_g_inner_of_smooth_sections g
    (gradG g ⟨f, hf⟩) (gradG g ⟨h, hh⟩)
  apply (hfgrad.integrable_mul hhgrad).mono' hc.aestronglyMeasurable
  filter_upwards with x
  exact g.abs_metric_inner_le_sqrt_metric_quadratic x _ _

private lemma green_compact_test (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hcs : HasCompactSupport h)
    (hp : Integrable (fun x => g.inner x (gradFun g h x) (gradFun g f x))
      (riemannianVolumeMeasure I M g)) :
    (∫ x, h x * ΔG g ⟨f, hf⟩ x ∂riemannianVolumeMeasure I M g) =
      -(∫ x, g.inner x (gradFun g h x) (gradFun g f x)
        ∂riemannianVolumeMeasure I M g) := by
  let X := gradG g ⟨f, hf⟩
  let Y := smoothSmul (I := I) h hh X
  have hy : HasCompactSupport Y := hcs.smul_right
  have hzero := integral_divergence_eq_zero_of_hasCompactSupport g Y hy
  have hi : Integrable (fun x => h x * ΔG g ⟨f, hf⟩ x)
      (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (hh.continuous.mul (Δ_g_contMDiff g ⟨f, hf⟩).continuous) hcs.mul_right
  have heq (x : M) : divergenceG g Y x = h x * ΔG g ⟨f, hf⟩ x +
      g.inner x (gradFun g h x) (gradFun g f x) := by
    rw [divergence_g_smoothSmul]
    have ha : tangentSectionAction X h x =
        g.inner x (X x) (gradFun g h x) :=
      tangentSectionAction_eq_inner_grad_g g ⟨h, hh⟩ X x
    rw [ha]
    change h x * ΔG g ⟨f, hf⟩ x + g.inner x (gradFun g f x) (gradFun g h x) = _
    rw [g.symm]
  simp_rw [heq] at hzero
  rw [integral_add hi hp] at hzero
  linarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma green_sublevel_gradient (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (R : ℝ) (x : M) :
    gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ R) x =
      (deriv DifferentialGeometry.Analysis.CutoffProfile.value (ρ x / R) / R) •
        gradFun g ρ x := by
  let φ : ℝ → ℝ := fun s => DifferentialGeometry.Analysis.CutoffProfile.value (s / R)
  have hφ : HasDerivAt φ
      (deriv DifferentialGeometry.Analysis.CutoffProfile.value (ρ x / R) / R) (ρ x) := by
    simpa only [φ, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using!
      ((DifferentialGeometry.Analysis.CutoffProfile.contDiff.differentiable (by simp)
        (ρ x / R)).hasDerivAt.comp (ρ x) ((hasDerivAt_id (ρ x)).div_const R))
  change gradFun g (fun y => φ (ρ y)) x = _
  rw [gradFun_comp g hφ.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x), hφ.deriv]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma green_cutoff_integral_limit {μ : Measure M} {u : M → ℝ}
    (hu : Integrable u μ) (χ : ℕ → M → ℝ)
    (hχ : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hb : ∀ n x, |χ n x| ≤ 1)
    (ht : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, χ n x * u x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
  · exact fun n => (hχ n).mul hu.aestronglyMeasurable
  · exact hu.norm
  · intro n
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hb n x) (abs_nonneg (u x))
  · filter_upwards with x
    simpa only [one_mul] using (ht x).mul_const (u x)

/-- Global Green identity with actual physical gradient lengths in L².
The raw Laplacian-bearing scalar need not be bounded or belong to L². -/
theorem global_green_of_lyapunov
    (g : SmoothRiemannianMetric I M) (ell : M → ℝ)
    (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hellpos : ∀ x, 1 ≤ ell x)
    (hellproper : IsProperMap ell)
    (hellenergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g))
    (hfLap : Integrable (ΔG g ⟨f, hf⟩) (riemannianVolumeMeasure I M g))
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (B : ℝ≥0) (hbound : ∀ x, |h x| ≤ B)
    (hhgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x))) 2
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => h x * ΔG g ⟨f, hf⟩ x) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => g.inner x (gradFun g h x) (gradFun g f x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, h x * ΔG g ⟨f, hf⟩ x ∂riemannianVolumeMeasure I M g) =
      -(∫ x, g.inner x (gradFun g h x) (gradFun g f x)
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨ell, hell⟩
  let χ : ℕ → M → ℝ := fun n => DifferentialGeometry.Analysis.sublevelCutoff ρ ((n : ℝ) + 1)
  let b : ℕ → M → ℝ := fun n x =>
    deriv DifferentialGeometry.Analysis.CutoffProfile.value (ell x / ((n : ℝ) + 1)) /
      ((n : ℝ) + 1)
  let D := DifferentialGeometry.Analysis.CutoffProfile.derivBound
  have hD : 0 ≤ D := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
  have hR (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hc (R : ℝ) : IsCompact {x | ell x ≤ R} := by
    have he : {x | ell x ≤ R} = ell ⁻¹' Icc 1 R := by
      ext x
      exact ⟨fun hx => ⟨hellpos x, hx⟩, fun hx => hx.2⟩
    rw [he]
    exact hellproper.isCompact_preimage isCompact_Icc
  have hχs (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (χ n) :=
    (DifferentialGeometry.Analysis.sublevelCutoff ρ _).contMDiff
  have hχcs (n : ℕ) : HasCompactSupport (χ n) :=
    DifferentialGeometry.Analysis.hasCompactSupport_sublevelCutoff ρ (hR n) (hc _)
  have hχb (n : ℕ) (x : M) : |χ n x| ≤ 1 := by
    have hm := DifferentialGeometry.Analysis.sublevelCutoff_mem_Icc ρ ((n : ℝ) + 1) x
    rw [abs_of_nonneg hm.1]
    exact hm.2
  have hevent (x : M) : ∀ᶠ n : ℕ in atTop, ell x ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (ell x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast := Nat.cast_le (α := ℝ).mpr hn
    linarith
  have hχt (x : M) : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent x] with n hn
    exact (DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ (hR n) hn).symm
  have hbt (x : M) : Tendsto (fun n => b n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent x] with n hn
    dsimp [b]
    rw [DifferentialGeometry.Analysis.CutoffProfile.deriv_zero_of_le
      ((div_le_one (hR n)).mpr hn), zero_div]
  have hbb (n : ℕ) (x : M) : |b n x| ≤ D := by
    dsimp [b]
    rw [abs_div, abs_of_pos (hR n)]
    exact (div_le_div_of_nonneg_right
      (DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound _)
      (hR n).le).trans (div_le_self hD (by norm_num))
  have hellgrad : MemLp (fun x => Real.sqrt
      (g.inner x (gradFun g ell x) (gradFun g ell x))) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hellenergy.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hellenergy
  have hp := green_pair_integrable g hh hf hhgrad hfgrad
  have hep := green_pair_integrable g hell hf hellgrad hfgrad
  have hu := green_bounded_mul hh.continuous.aestronglyMeasurable hep hbound
  have hprod := green_bounded_mul hh.continuous.aestronglyMeasurable hfLap hbound
  refine ⟨hprod, hp, ?_⟩
  let P : M → ℝ := fun x => g.inner x (gradFun g h x) (gradFun g f x)
  let U : M → ℝ := fun x => h x * g.inner x (gradFun g ell x) (gradFun g f x)
  have hform (n : ℕ) (x : M) :
      g.inner x (gradFun g (fun y => χ n y * h y) x) (gradFun g f x) =
        χ n x * P x + b n x * U x := by
    have hg : gradFun g (fun y => χ n y * h y) x =
        χ n x • gradFun g h x + h x • gradFun g (χ n) x :=
      gradientFun_mul g ((hχs n).mdifferentiable (by simp) x)
        (hh.mdifferentiable (by simp) x)
    rw [hg]
    have hgc : gradFun g (χ n) x = b n x • gradFun g ell x :=
      green_sublevel_gradient g ρ ((n : ℝ) + 1) x
    rw [hgc]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, P, U]
    ring
  have hbm (n : ℕ) : AEStronglyMeasurable (b n) μ := by
    have hd := DifferentialGeometry.Analysis.CutoffProfile.contDiff.continuous_deriv (by simp)
    exact ((hd.comp (hell.continuous.div_const _)).div_const _).aestronglyMeasurable
  have hei (n : ℕ) : Integrable (fun x => b n x * U x) μ :=
    green_bounded_mul (hbm n) hu (hbb n)
  have hpi (n : ℕ) : Integrable (fun x => χ n x * P x) μ :=
    green_bounded_mul (hχs n).continuous.aestronglyMeasurable hp (hχb n)
  have htest (n : ℕ) :
      (∫ x, χ n x * (h x * ΔG g ⟨f, hf⟩ x) ∂μ) =
        -((∫ x, χ n x * P x ∂μ) + (∫ x, b n x * U x ∂μ)) := by
    have hip : Integrable
        (fun x => g.inner x (gradFun g (fun y => χ n y * h y) x) (gradFun g f x)) μ :=
      ((hpi n).add (hei n)).congr (Eventually.of_forall (fun x => (hform n x).symm))
    have hg := green_compact_test g hf ((hχs n).mul hh) (hχcs n).mul_right hip
    calc
      _ = ∫ x, (χ n x * h x) * ΔG g ⟨f, hf⟩ x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = -(∫ x, g.inner x (gradFun g (fun y => χ n y * h y) x)
          (gradFun g f x) ∂μ) := hg
      _ = _ := by simp_rw [hform]; rw [integral_add (hpi n) (hei n)]
  have he0 : Tendsto (fun n => ∫ x, b n x * U x ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => b n x * U x) (f := fun _ => (0 : ℝ))
      (fun x => D * ‖U x‖)
      (fun n => (hei n).aestronglyMeasurable) (hu.norm.const_mul D)
      (fun n => Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_right (hbb n x) (abs_nonneg (U x))))
      (Eventually.of_forall (fun x => by simpa only [zero_mul] using (hbt x).mul_const (U x)))
    simpa only [integral_zero] using ht
  have hleft := green_cutoff_integral_limit hprod χ
    (fun n => (hχs n).continuous.aestronglyMeasurable) hχb hχt
  have hright := green_cutoff_integral_limit hp χ
    (fun n => (hχs n).continuous.aestronglyMeasurable) hχb hχt
  have hlim := (hright.add he0).neg
  have hsame := hleft.congr (fun n => htest n)
  simpa only [add_zero] using tendsto_nhds_unique hsame hlim

/-- The native Laplacian has zero integral without requiring the raw scalar
itself to lie in L² or be bounded. The test is the raw constant one. -/
theorem integral_laplacian_eq_zero_of_lyapunov
    (g : SmoothRiemannianMetric I M) (ell : M → ℝ)
    (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hellpos : ∀ x, 1 ≤ ell x)
    (hellproper : IsProperMap ell)
    (hellenergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g))
    (hfLap : Integrable (ΔG g ⟨f, hf⟩) (riemannianVolumeMeasure I M g)) :
    (∫ x, ΔG g ⟨f, hf⟩ x ∂riemannianVolumeMeasure I M g) = 0 := by
  have hg : MemLp (fun x => Real.sqrt (g.inner x
      (gradFun g (fun _ : M => (1 : ℝ)) x) (gradFun g (fun _ : M => (1 : ℝ)) x)))
      2 (riemannianVolumeMeasure I M g) := by
    simpa only [gradFun_const, map_zero, Real.sqrt_zero] using!
      (MemLp.zero (μ := riemannianVolumeMeasure I M g) (ε := ℝ) (p := 2))
  have hgreen := (global_green_of_lyapunov g ell hell hellpos hellproper hellenergy
    f hf hfgrad hfLap (fun _ => 1) contMDiff_const 1 (by intro x; simp) hg).2.2
  simpa only [gradFun_const, map_zero, zero_apply,
    one_mul, integral_zero, neg_zero] using hgreen

/-- Symmetry of the native Laplacian pairing for bounded smooth scalars
with physical L² gradients and integrable native Laplacians. -/
theorem global_green_symmetry_of_lyapunov
    (g : SmoothRiemannianMetric I M) (ell : M → ℝ)
    (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hellpos : ∀ x, 1 ≤ ell x)
    (hellproper : IsProperMap ell)
    (hellenergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g))
    (hfLap : Integrable (ΔG g ⟨f, hf⟩) (riemannianVolumeMeasure I M g))
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (B : ℝ≥0) (hbound : ∀ x, |h x| ≤ B)
    (hhgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x))) 2
      (riemannianVolumeMeasure I M g))
    (A : ℝ≥0) (hfbound : ∀ x, |f x| ≤ A)
    (hhLap : Integrable (ΔG g ⟨h, hh⟩) (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => h x * ΔG g ⟨f, hf⟩ x) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * ΔG g ⟨h, hh⟩ x) (riemannianVolumeMeasure I M g) ∧
    (∫ x, h x * ΔG g ⟨f, hf⟩ x ∂riemannianVolumeMeasure I M g) =
      (∫ x, f x * ΔG g ⟨h, hh⟩ x ∂riemannianVolumeMeasure I M g) := by
  have h₁ := global_green_of_lyapunov g ell hell hellpos hellproper hellenergy
    f hf hfgrad hfLap h hh B hbound hhgrad
  have h₂ := global_green_of_lyapunov g ell hell hellpos hellproper hellenergy
    h hh hhgrad hhLap f hf A hfbound hfgrad
  refine ⟨h₁.1, h₂.1, ?_⟩
  rw [h₁.2.2, h₂.2.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact g.symm x _ _

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
