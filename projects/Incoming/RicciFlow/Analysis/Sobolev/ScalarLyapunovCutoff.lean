/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarDistanceDomain
import DifferentialGeometry.Topology.Manifold.SublevelCutoff
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Compact scalar cutoffs from a finite-energy proper exhaustion

A native smooth proper scalar bounded below by one supplies compact smooth
sublevel cutoffs. Their actual metric gradient energy is bounded by a fixed
multiple of the exhaustion energy divided by the squared cutoff radius.
The whole sequence converges pointwise to one and its gradient tends to zero
in actual L². A finite-volume consumer supplies the cutoffs to the existing
native scalar H¹ approximation theorem.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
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

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma cutoff_energy_nonneg (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) : 0 ≤ g.inner x (gradFun g f x) (gradFun g f x) := by
  by_cases hz : gradFun g f x = 0
  · simp only [hz, map_zero, le_refl]
  · exact (g.pos x _ hz).le

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sublevel_gradient (g : SmoothRiemannianMetric I M)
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

omit [I.Boundaryless] in
private lemma length_norm_tendsto (g : SmoothRiemannianMetric I M) (χ : ℕ → M → ℝ)
    (hm : ∀ k, MemLp (fun x => Real.sqrt
      (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
        (riemannianVolumeMeasure I M g))
    (he : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun k x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))
  have heq (k : ℕ) : (eLpNorm (q k) 2 μ).toReal =
      Real.sqrt (∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ∂μ) := by
    have hsq : ‖(hm k).toLp (q k)‖ ^ 2 =
        ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hm k).coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (cutoff_energy_nonneg g (χ k) x)
    rw [← Lp.norm_toLp (q k) (hm k), ← hsq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  apply (ENNReal.tendsto_toReal_zero_iff (fun k => (hm k).eLpNorm_lt_top.ne)).mp
  change Tendsto (fun k => (eLpNorm (q k) 2 μ).toReal) atTop (𝓝 0)
  simp_rw [heq]
  simpa only [μ, Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp he

/-- A proper smooth scalar bounded below by one and with finite actual gradient
energy produces compact smooth sublevel cutoffs with a quantitative energy bound
and whole-sequence convergence. No finite-volume hypothesis is used. -/
theorem exists_scalar_cutoffs_of_finite_energy_proper
    (g : SmoothRiemannianMetric I M) (ell : M → ℝ)
    (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (hproper : IsProperMap ell)
    (henergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g)) :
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
          ∫ x, g.inner x (gradFun g ell x) (gradFun g ell x)
            ∂riemannianVolumeMeasure I M g) ∧
      (∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
      Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x)
        ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨ell, hell⟩
  let C := DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 1
  let χ : ℕ → M → ℝ := fun k => DifferentialGeometry.Analysis.sublevelCutoff ρ ((k : ℝ) + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hR (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity
  have hc (R : ℝ) : IsCompact {x | ell x ≤ R} := by
    have hs : {x | ell x ≤ R} = ell ⁻¹' Icc 1 R := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Icc]
      exact ⟨fun h => ⟨hpos x, h⟩, fun h => h.2⟩
    rw [hs]
    exact hproper.isCompact_preimage isCompact_Icc
  have hs (k : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (χ k) :=
    (DifferentialGeometry.Analysis.sublevelCutoff ρ _).contMDiff
  have hpoint (k : ℕ) (x : M) :
      g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ≤
        C / ((k : ℝ) + 1) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) := by
    have hd := DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound
      (ell x / ((k : ℝ) + 1))
    have hb := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
    have hd2 : (deriv DifferentialGeometry.Analysis.CutoffProfile.value
        (ell x / ((k : ℝ) + 1))) ^ 2 ≤ C := by
      have hh := sq_le_sq₀ (abs_nonneg _) hb |>.mpr hd
      rw [sq_abs] at hh
      dsimp [C]
      linarith
    change g.inner x (gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ _) x)
      (gradFun g (DifferentialGeometry.Analysis.sublevelCutoff ρ _) x) ≤ _
    rw [sublevel_gradient]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hcoef : (deriv DifferentialGeometry.Analysis.CutoffProfile.value
        (ell x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) ^ 2 ≤ C / ((k : ℝ) + 1) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hd2 (sq_nonneg _)
    convert mul_le_mul_of_nonneg_right hcoef (cutoff_energy_nonneg g ell x) using 1
    dsimp [ρ]
    ring
  have hi (k : ℕ) : Integrable
      (fun x => g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))
      (riemannianVolumeMeasure I M g) := by
    have hcont := TangentBundle.continuous_g_inner_of_smooth_sections g
      (gradG g ⟨χ k, hs k⟩) (gradG g ⟨χ k, hs k⟩)
    exact (henergy.const_mul (C / ((k : ℝ) + 1) ^ 2)).mono_nonneg
      (hcont.aestronglyMeasurable) (Eventually.of_forall (cutoff_energy_nonneg g (χ k)))
      (Eventually.of_forall (hpoint k))
  have hm (k : ℕ) : MemLp (fun x => Real.sqrt
      (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g) := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hi k).aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (cutoff_energy_nonneg g (χ k) _)] using hi k
  have hb (k : ℕ) : (∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x)
      ∂riemannianVolumeMeasure I M g) ≤ C / ((k : ℝ) + 1) ^ 2 *
        ∫ x, g.inner x (gradFun g ell x) (gradFun g ell x)
          ∂riemannianVolumeMeasure I M g := by
    rw [← integral_const_mul]
    exact integral_mono (hi k) (henergy.const_mul _) (hpoint k)
  have he : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => integral_nonneg (cutoff_energy_nonneg g (χ k))) hb
    have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul C
    have ht' := ht.mul_const (∫ x, g.inner x (gradFun g ell x) (gradFun g ell x)
      ∂riemannianVolumeMeasure I M g)
    simpa only [one_div, inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul] using ht'
  refine ⟨C, χ, hC, ?_, ?_, he, length_norm_tendsto g χ hm he⟩
  · intro k
    exact ⟨hs k, DifferentialGeometry.Analysis.hasCompactSupport_sublevelCutoff ρ (hR k)
      (hc _), DifferentialGeometry.Analysis.sublevelCutoff_mem_Icc ρ _,
      fun x hx => DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ (hR k) hx,
      DifferentialGeometry.Analysis.tsupport_sublevelCutoff_subset ρ (hR k),
      hi k, hm k, hb k⟩
  · intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (ell x)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    exact (DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ (hR k) (by
      change ell x ≤ (k : ℝ) + 1
      linarith)).symm

/-- The constructed Lyapunov cutoffs supply the native bounded intrinsic
Lipschitz H¹ approximation and its unique limit, with exact energy. -/
theorem intrinsic_lipschitz_exists_unique_tensorH1_of_finite_energy_proper
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {u : M → ℝ} {L B : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y)
    (hB : ∀ x, ‖u x‖₊ ≤ B)
    (ell : M → ℝ)
    (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (hproper : IsProperMap ell)
    (henergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g)) :
    HasWeakRiemannianGradLp g u (fun x => gradFun g u x) ∧
    ∃ hu : MemLp u 2 (riemannianVolumeMeasure I M g),
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
        2 (riemannianVolumeMeasure I M g) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ (L : ℝ)) ∧
      Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
        (riemannianVolumeMeasure I M g) ∧
      ∃ (v : ℕ → M → ℝ)
        (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k)),
        Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun x => Real.sqrt
          (g.inner x (gradFun g (v k) x - gradFun g u x)
            (gradFun g (v k) x - gradFun g u x))) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        ∃! a : TensorH1Compl g 0 0,
          scalarH1ToL2 g a = hu.toLp u ∧
          Tendsto (fun k => smoothToTensorH1Compl g 0 0
            ⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2⟩) atTop (𝓝 a) ∧
          ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
            ∫ x, g.inner x (gradFun g u x) (gradFun g u x)
              ∂riemannianVolumeMeasure I M g := by
  obtain ⟨C, χ, hC, hk, hlim, he, hn⟩ :=
    exists_scalar_cutoffs_of_finite_energy_proper g ell hell hpos hproper henergy
  exact intrinsic_lipschitz_exists_unique_tensorH1_of_cutoffs g hLip hB χ
    (fun k => (hk k).1) (fun k => (hk k).2.1) (fun k => (hk k).2.2.1) hlim he

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
