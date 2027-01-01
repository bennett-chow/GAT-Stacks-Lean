/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff

/-!
# Scalar Lyapunov cutoffs uniform across a metric family

A single smooth positive proper exhaustion with uniformly bounded actual
physical gradient energy yields one compact cutoff sequence, with uniform
energy and metric-length L² bounds over an arbitrary selected family of metrics.
The sequence depends only on the exhaustion and fixed scalar profile.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma uniform_energy_nonneg (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) : 0 ≤ g.inner x (gradFun g f x) (gradFun g f x) := by
  by_cases hz : gradFun g f x = 0
  · simp only [hz, map_zero, le_refl]
  · exact (g.pos x _ hz).le

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma uniform_sublevel_gradient (g : SmoothRiemannianMetric I M)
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
private lemma length_norm_toReal (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hm : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g)) :
    (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g)).toReal =
      Real.sqrt (∫ x, g.inner x (gradFun g f x) (gradFun g f x)
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))
  have hsq : ‖hm.toLp q‖ ^ 2 = ∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (uniform_energy_nonneg g f x)
  rw [← Lp.norm_toLp q hm, ← hsq]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- One metric-independent sublevel cutoff sequence has vanishing actual
Riemannian gradient energy and L² length uniformly across every selected metric
whose exhaustion energy has the supplied uniform bound. Empty index sets require
no reference metric. -/
theorem exists_uniform_scalar_cutoffs_of_finite_energy_proper
    {T : Type*} (S : Set T) (g : T → SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (hproper : IsProperMap ell)
    (B : ℝ) (hB : 0 ≤ B)
    (henergy : ∀ t ∈ S, Integrable
      (fun x => (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x))
      (riemannianVolumeMeasure I M (g t)))
    (hbound : ∀ t ∈ S, (∫ x, (g t).inner x
      (gradFun (g t) ell x) (gradFun (g t) ell x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ B) :
    ∃ (C : ℝ) (χ : ℕ → M → ℝ), 0 < C ∧
      (∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        (∀ x, χ n x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, ell x ≤ (n : ℝ) + 1 → χ n x = 1) ∧
        tsupport (χ n) ⊆ {x | ell x ≤ 2 * ((n : ℝ) + 1)}) ∧
      (∀ n t, t ∈ S →
        Integrable (fun x => (g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x)) (riemannianVolumeMeasure I M (g t)) ∧
        MemLp (fun x => Real.sqrt ((g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x))) 2 (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (g t).inner x (gradFun (g t) (χ n) x) (gradFun (g t) (χ n) x)
          ∂riemannianVolumeMeasure I M (g t)) ≤ C / ((n : ℝ) + 1) ^ 2 *
          (∫ x, (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)
            ∂riemannianVolumeMeasure I M (g t)) ∧
        C / ((n : ℝ) + 1) ^ 2 * (∫ x, (g t).inner x
          (gradFun (g t) ell x) (gradFun (g t) ell x)
            ∂riemannianVolumeMeasure I M (g t)) ≤ C / ((n : ℝ) + 1) ^ 2 * B) ∧
      (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
        0 ≤ (∫ x, (g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x) ∂riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x) ∂riemannianVolumeMeasure I M (g t)) ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
        eLpNorm (fun x => Real.sqrt ((g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x))) 2 (riemannianVolumeMeasure I M (g t)) ≤
            ENNReal.ofReal ε) := by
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
  have hall (t : T) (ht : t ∈ S) : ∀ k,
      Integrable (fun x => (g t).inner x (gradFun (g t) (χ k) x)
        (gradFun (g t) (χ k) x)) (riemannianVolumeMeasure I M (g t)) ∧
      MemLp (fun x => Real.sqrt ((g t).inner x (gradFun (g t) (χ k) x)
        (gradFun (g t) (χ k) x))) 2 (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, (g t).inner x (gradFun (g t) (χ k) x) (gradFun (g t) (χ k) x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ C / ((k : ℝ) + 1) ^ 2 *
        (∫ x, (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)
          ∂riemannianVolumeMeasure I M (g t)) := by
    let q := g t
    have henergy' := henergy t ht
    have hpoint (k : ℕ) (x : M) :
        q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x) ≤
          C / ((k : ℝ) + 1) ^ 2 * q.inner x (gradFun q ell x) (gradFun q ell x) := by
      have hd := DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound
        (ell x / ((k : ℝ) + 1))
      have hb := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
      have hd2 : (deriv DifferentialGeometry.Analysis.CutoffProfile.value
          (ell x / ((k : ℝ) + 1))) ^ 2 ≤ C := by
        have hh := sq_le_sq₀ (abs_nonneg _) hb |>.mpr hd
        rw [sq_abs] at hh
        dsimp [C]
        linarith
      change q.inner x (gradFun q (DifferentialGeometry.Analysis.sublevelCutoff ρ _) x)
        (gradFun q (DifferentialGeometry.Analysis.sublevelCutoff ρ _) x) ≤ _
      rw [uniform_sublevel_gradient]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hcoef : (deriv DifferentialGeometry.Analysis.CutoffProfile.value
          (ell x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) ^ 2 ≤ C / ((k : ℝ) + 1) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right hd2 (sq_nonneg _)
      convert mul_le_mul_of_nonneg_right hcoef (uniform_energy_nonneg q ell x) using 1
      dsimp [ρ]
      ring
    have hi (k : ℕ) : Integrable
        (fun x => q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x))
        (riemannianVolumeMeasure I M q) := by
      have hcont := TangentBundle.continuous_g_inner_of_smooth_sections q
        (gradG q ⟨χ k, hs k⟩) (gradG q ⟨χ k, hs k⟩)
      exact (henergy'.const_mul (C / ((k : ℝ) + 1) ^ 2)).mono_nonneg
        (hcont.aestronglyMeasurable) (Eventually.of_forall (uniform_energy_nonneg q (χ k)))
        (Eventually.of_forall (hpoint k))
    have hm (k : ℕ) : MemLp (fun x => Real.sqrt
        (q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x))) 2
        (riemannianVolumeMeasure I M q) := by
      apply (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hi k).aestronglyMeasurable)).mpr
      simpa only [Real.sq_sqrt (uniform_energy_nonneg q (χ k) _)] using hi k
    have hb (k : ℕ) : (∫ x, q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x)
        ∂riemannianVolumeMeasure I M q) ≤ C / ((k : ℝ) + 1) ^ 2 *
          ∫ x, q.inner x (gradFun q ell x) (gradFun q ell x)
            ∂riemannianVolumeMeasure I M q := by
      rw [← integral_const_mul]
      exact integral_mono (hi k) (henergy'.const_mul _) (hpoint k)
    exact fun k => ⟨hi k, hm k, hb k⟩
  have hb (k : ℕ) (t : T) (ht : t ∈ S) : C / ((k : ℝ) + 1) ^ 2 *
      (∫ x, (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ C / ((k : ℝ) + 1) ^ 2 * B :=
    mul_le_mul_of_nonneg_left (hbound t ht) (div_nonneg hC.le (sq_nonneg _))
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      C / ((k : ℝ) + 1) ^ 2 * B ∈ Icc (0 : ℝ) ε := by
    have hlim : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) ^ 2 * B) atTop (𝓝 0) := by
      have ht :=
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul C).mul_const B
      simpa only [one_div, inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_mul] using ht
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
    exact ⟨N, fun k hk => ⟨mul_nonneg (div_nonneg hC.le (sq_nonneg _)) hB,
      (hN k hk).le⟩⟩
  refine ⟨C, χ, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨hs k, DifferentialGeometry.Analysis.hasCompactSupport_sublevelCutoff ρ (hR k)
      (hc _), DifferentialGeometry.Analysis.sublevelCutoff_mem_Icc ρ _,
      fun x hx => DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ (hR k) hx,
      DifferentialGeometry.Analysis.tsupport_sublevelCutoff_subset ρ (hR k)⟩
  · intro k t ht
    exact ⟨(hall t ht k).1, (hall t ht k).2.1, (hall t ht k).2.2, hb k t ht⟩
  · intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (ell x)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    exact (DifferentialGeometry.Analysis.sublevelCutoff_eq_one ρ (hR k) (by
      change ell x ≤ (k : ℝ) + 1
      linarith)).symm
  · intro ε hε
    obtain ⟨N, hN⟩ := hsmall ε hε
    refine ⟨N, fun k hk t ht => ⟨integral_nonneg (uniform_energy_nonneg (g t) (χ k)), ?_⟩⟩
    exact (hall t ht k).2.2.trans ((hb k t ht).trans (hN k hk).2)
  · intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk t ht => ?_⟩
    have hm := (hall t ht k).2.1
    have hnorm := length_norm_toReal (g t) (χ k) hm
    have he := (hall t ht k).2.2.trans ((hb k t ht).trans (hN k hk).2)
    have hr : Real.sqrt (∫ x, (g t).inner x (gradFun (g t) (χ k) x)
        (gradFun (g t) (χ k) x) ∂riemannianVolumeMeasure I M (g t)) ≤ ε := by
      simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt he
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne, hnorm]
    exact ENNReal.ofReal_le_ofReal hr

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
