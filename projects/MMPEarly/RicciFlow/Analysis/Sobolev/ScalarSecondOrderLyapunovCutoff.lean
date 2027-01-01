/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarUniformLyapunovCutoff
import RicciFlow.Geometry.Operator.ScalarLaplacianChain

/-!
# One Lyapunov cutoff sequence with uniform first- and second-order control

The literal scalar profile produces one sequence across the entire selected metric
family. Actual gradient energy and physical L1 Laplacian estimates use that same
sequence, with the native plus div-grad chain rule and no finite-volume assumption.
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
private lemma second_energy_nonneg (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) : 0 ≤ g.inner x (gradFun g f x) (gradFun g f x) := by
  by_cases hz : gradFun g f x = 0
  · simp only [hz, map_zero, le_refl]
  · exact (g.pos x _ hz).le

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma second_sublevel_gradient (g : SmoothRiemannianMetric I M)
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
private lemma second_length_norm_toReal (g : SmoothRiemannianMetric I M) (f : M → ℝ)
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
    exact Real.sq_sqrt (second_energy_nonneg g f x)
  rw [← Lp.norm_toLp q hm, ← hsq]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

omit [T2Space M] [SigmaCompactSpace M] in
private lemma second_sublevel_laplacian (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (R : ℝ) (x : M) :
    ΔG g (DifferentialGeometry.Analysis.sublevelCutoff ρ R) x =
      deriv DifferentialGeometry.Analysis.CutoffProfile.value (ρ x / R) / R * ΔG g ρ x +
      deriv (deriv DifferentialGeometry.Analysis.CutoffProfile.value) (ρ x / R) / R ^ 2 *
        g.inner x (gradFun g ρ x) (gradFun g ρ x) := by
  let φ : ℝ → ℝ := fun s => DifferentialGeometry.Analysis.CutoffProfile.value (s / R)
  have hs : ContDiff ℝ ∞ φ :=
    DifferentialGeometry.Analysis.CutoffProfile.contDiff.comp (contDiff_id.div_const R)
  have hd (s : ℝ) : HasDerivAt φ
      (deriv DifferentialGeometry.Analysis.CutoffProfile.value (s / R) / R) s := by
    simpa only [φ, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using!
      ((DifferentialGeometry.Analysis.CutoffProfile.contDiff.differentiable (by simp)
        (s / R)).hasDerivAt.comp s ((hasDerivAt_id s).div_const R))
  have hd1 : deriv φ = fun s => deriv DifferentialGeometry.Analysis.CutoffProfile.value
      (s / R) / R := funext fun s => (hd s).deriv
  have hds : ContDiff ℝ ∞ (deriv DifferentialGeometry.Analysis.CutoffProfile.value) := by
    simpa only [Function.iterate_one] using
      DifferentialGeometry.Analysis.CutoffProfile.contDiff.iterate_deriv 1
  have hd2 : deriv (deriv φ) (ρ x) =
      deriv (deriv DifferentialGeometry.Analysis.CutoffProfile.value) (ρ x / R) / R ^ 2 := by
    rw [hd1]
    have h := ((hds.differentiable (by simp) (ρ x / R)).hasDerivAt.comp (ρ x)
      ((hasDerivAt_id (ρ x)).div_const R)).div_const R
    have he := h.deriv
    simp only [Function.comp_def, id_eq] at he
    rw [he]
    ring
  have hc := Δ_g_comp_smooth g ρ φ hs x
  change ΔG g (DifferentialGeometry.Analysis.sublevelCutoff ρ R) x = _ at hc
  rw [(hd (ρ x)).deriv, hd2] at hc
  exact hc

/-- A single literal compact cutoff sequence has uniform actual gradient L² and
Laplacian L¹ control across every selected physical metric. -/
theorem exists_uniform_second_order_scalar_cutoffs
    {T : Type*} (S : Set T) (g : T → SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (hproper : IsProperMap ell)
    (BE BD : ℝ) (hBE : 0 ≤ BE) (hBD : 0 ≤ BD)
    (henergy : ∀ t ∈ S, Integrable
      (fun x => (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x))
      (riemannianVolumeMeasure I M (g t)))
    (hbound : ∀ t ∈ S, (∫ x, (g t).inner x
      (gradFun (g t) ell x) (gradFun (g t) ell x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ BE)
    (hlaplacian : ∀ t ∈ S, Integrable (ΔG (g t) ⟨ell, hell⟩)
      (riemannianVolumeMeasure I M (g t)))
    (hlapbound : ∀ t ∈ S, (∫ x, |ΔG (g t) ⟨ell, hell⟩ x|
      ∂riemannianVolumeMeasure I M (g t)) ≤ BD) :
    ∃ (C : ℝ) (χ : ℕ → C^∞⟮I, M; ℝ⟯), 0 < C ∧
      (∀ n x, χ n x = DifferentialGeometry.Analysis.CutoffProfile.value
        (ell x / ((n : ℝ) + 1))) ∧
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
            ∂riemannianVolumeMeasure I M (g t)) ≤ C / ((n : ℝ) + 1) ^ 2 * BE) ∧
      (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
        0 ≤ (∫ x, (g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x) ∂riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, (g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x) ∂riemannianVolumeMeasure I M (g t)) ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
        eLpNorm (fun x => Real.sqrt ((g t).inner x (gradFun (g t) (χ n) x)
          (gradFun (g t) (χ n) x))) 2 (riemannianVolumeMeasure I M (g t)) ≤
            ENNReal.ofReal ε) ∧
      (∀ n t x, ΔG (g t) (χ n) x =
        deriv DifferentialGeometry.Analysis.CutoffProfile.value (ell x / ((n : ℝ) + 1)) /
          ((n : ℝ) + 1) * ΔG (g t) ⟨ell, hell⟩ x +
        deriv (deriv DifferentialGeometry.Analysis.CutoffProfile.value)
          (ell x / ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2 *
            (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)) ∧
      (∀ n t, t ∈ S → Integrable (ΔG (g t) (χ n))
          (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, |ΔG (g t) (χ n) x| ∂riemannianVolumeMeasure I M (g t)) ≤
          C / ((n : ℝ) + 1) * BD + C / ((n : ℝ) + 1) ^ 2 * BE) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
        (∫ x, |ΔG (g t) (χ n) x| ∂riemannianVolumeMeasure I M (g t)) ≤ ε) := by
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨ell, hell⟩
  let C := DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 +
    DifferentialGeometry.Analysis.CutoffProfile.derivBound + 1
  let χ : ℕ → C^∞⟮I, M; ℝ⟯ := fun k => DifferentialGeometry.Analysis.sublevelCutoff ρ ((k : ℝ) + 1)
  have hC : 0 < C := by
    have hb := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
    dsimp [C]
    positivity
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
      rw [second_sublevel_gradient]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hcoef : (deriv DifferentialGeometry.Analysis.CutoffProfile.value
          (ell x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) ^ 2 ≤ C / ((k : ℝ) + 1) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right hd2 (sq_nonneg _)
      convert mul_le_mul_of_nonneg_right hcoef (second_energy_nonneg q ell x) using 1
      dsimp [ρ]
      ring
    have hi (k : ℕ) : Integrable
        (fun x => q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x))
        (riemannianVolumeMeasure I M q) := by
      have hcont := TangentBundle.continuous_g_inner_of_smooth_sections q
        (gradG q ⟨χ k, hs k⟩) (gradG q ⟨χ k, hs k⟩)
      exact (henergy'.const_mul (C / ((k : ℝ) + 1) ^ 2)).mono_nonneg
        (hcont.aestronglyMeasurable) (Eventually.of_forall (second_energy_nonneg q (χ k)))
        (Eventually.of_forall (hpoint k))
    have hm (k : ℕ) : MemLp (fun x => Real.sqrt
        (q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x))) 2
        (riemannianVolumeMeasure I M q) := by
      apply (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hi k).aestronglyMeasurable)).mpr
      simpa only [Real.sq_sqrt (second_energy_nonneg q (χ k) _)] using hi k
    have hb (k : ℕ) : (∫ x, q.inner x (gradFun q (χ k) x) (gradFun q (χ k) x)
        ∂riemannianVolumeMeasure I M q) ≤ C / ((k : ℝ) + 1) ^ 2 *
          ∫ x, q.inner x (gradFun q ell x) (gradFun q ell x)
            ∂riemannianVolumeMeasure I M q := by
      rw [← integral_const_mul]
      exact integral_mono (hi k) (henergy'.const_mul _) (hpoint k)
    exact fun k => ⟨hi k, hm k, hb k⟩
  have hb (k : ℕ) (t : T) (ht : t ∈ S) : C / ((k : ℝ) + 1) ^ 2 *
      (∫ x, (g t).inner x (gradFun (g t) ell x) (gradFun (g t) ell x)
        ∂riemannianVolumeMeasure I M (g t)) ≤ C / ((k : ℝ) + 1) ^ 2 * BE :=
    mul_le_mul_of_nonneg_left (hbound t ht) (div_nonneg hC.le (sq_nonneg _))
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      C / ((k : ℝ) + 1) ^ 2 * BE ∈ Icc (0 : ℝ) ε := by
    have hlim : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) ^ 2 * BE) atTop (𝓝 0) := by
      have ht :=
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul C).mul_const BE
      simpa only [one_div, inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_mul] using ht
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
    exact ⟨N, fun k hk => ⟨mul_nonneg (div_nonneg hC.le (sq_nonneg _)) hBE,
      (hN k hk).le⟩⟩
  have hlap (k : ℕ) (t : T) (ht : t ∈ S) :
      Integrable (ΔG (g t) (χ k)) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, |ΔG (g t) (χ k) x| ∂riemannianVolumeMeasure I M (g t)) ≤
        C / ((k : ℝ) + 1) * BD + C / ((k : ℝ) + 1) ^ 2 * BE := by
    let q := g t
    let R : ℝ := (k : ℝ) + 1
    have hRp : 0 < R := hR k
    have hbC : DifferentialGeometry.Analysis.CutoffProfile.derivBound ≤ C := by
      dsimp [C]
      nlinarith [sq_nonneg DifferentialGeometry.Analysis.CutoffProfile.derivBound]
    have hpoint (x : M) : |ΔG q (χ k) x| ≤
        C / R * |ΔG q ρ x| + C / R ^ 2 * q.inner x (gradFun q ell x) (gradFun q ell x) := by
      rw [second_sublevel_laplacian]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_div, abs_mul, abs_div, abs_of_pos hRp, abs_of_pos (sq_pos_of_pos hRp),
        abs_of_nonneg (second_energy_nonneg q ρ x)]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            ((DifferentialGeometry.Analysis.CutoffProfile.abs_deriv_le_derivBound _).trans hbC)
            hRp.le) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            ((DifferentialGeometry.Analysis.CutoffProfile.abs_deriv2_le_derivBound _).trans hbC)
            (sq_nonneg R)) (second_energy_nonneg q ρ x)
    have hdabs : Integrable (fun x => |ΔG q ρ x|) (riemannianVolumeMeasure I M q) := by
      simpa only [Real.norm_eq_abs] using (hlaplacian t ht).norm
    have he : Integrable (fun x => q.inner x (gradFun q ell x) (gradFun q ell x))
        (riemannianVolumeMeasure I M q) := henergy t ht
    have henv : Integrable (fun x => C / R * |ΔG q ρ x| + C / R ^ 2 *
        q.inner x (gradFun q ell x) (gradFun q ell x)) (riemannianVolumeMeasure I M q) :=
      (hdabs.const_mul (C / R)).add (he.const_mul (C / R ^ 2))
    have hi : Integrable (ΔG q (χ k)) (riemannianVolumeMeasure I M q) := by
      apply henv.mono' (Δ_g_contMDiff q (χ k)).continuous.aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, Pi.add_apply, q] using! hpoint x
    refine ⟨hi, ?_⟩
    have hiabs : Integrable (fun x => |ΔG q (χ k) x|) (riemannianVolumeMeasure I M q) := by
      simpa only [Real.norm_eq_abs] using hi.norm
    calc
      (∫ x, |ΔG q (χ k) x| ∂riemannianVolumeMeasure I M q) ≤
          ∫ x, C / R * |ΔG q ρ x| + C / R ^ 2 *
            q.inner x (gradFun q ell x) (gradFun q ell x)
              ∂riemannianVolumeMeasure I M q := by
        exact integral_mono hiabs henv hpoint
      _ = C / R * (∫ x, |ΔG q ρ x| ∂riemannianVolumeMeasure I M q) +
          C / R ^ 2 * (∫ x, q.inner x (gradFun q ell x) (gradFun q ell x)
            ∂riemannianVolumeMeasure I M q) := by
        rw [integral_add (hdabs.const_mul _) ((henergy t ht).const_mul _),
          integral_const_mul, integral_const_mul]
      _ ≤ C / R * BD + C / R ^ 2 * BE := add_le_add
        (mul_le_mul_of_nonneg_left (hlapbound t ht) (div_nonneg hC.le hRp.le))
        (mul_le_mul_of_nonneg_left (hbound t ht) (div_nonneg hC.le (sq_nonneg R)))
  have hsmallD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      C / ((k : ℝ) + 1) * BD + C / ((k : ℝ) + 1) ^ 2 * BE ∈ Icc (0 : ℝ) ε := by
    have hlim : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) * BD +
        C / ((k : ℝ) + 1) ^ 2 * BE) atTop (𝓝 0) := by
      have ht := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const BD).add
        ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul C).mul_const BE)
      simpa only [one_div, inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_mul, zero_add] using ht
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
    exact ⟨N, fun k hk => ⟨add_nonneg (mul_nonneg (div_nonneg hC.le (hR k).le) hBD)
      (mul_nonneg (div_nonneg hC.le (sq_nonneg _)) hBE), (hN k hk).le⟩⟩
  refine ⟨C, χ, hC, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, hlap, ?_⟩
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
    refine ⟨N, fun k hk t ht => ⟨integral_nonneg (second_energy_nonneg (g t) (χ k)), ?_⟩⟩
    exact (hall t ht k).2.2.trans ((hb k t ht).trans (hN k hk).2)
  · intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk t ht => ?_⟩
    have hm := (hall t ht k).2.1
    have hnorm := second_length_norm_toReal (g t) (χ k) hm
    have he := (hall t ht k).2.2.trans ((hb k t ht).trans (hN k hk).2)
    have hr : Real.sqrt (∫ x, (g t).inner x (gradFun (g t) (χ k) x)
        (gradFun (g t) (χ k) x) ∂riemannianVolumeMeasure I M (g t)) ≤ ε := by
      simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt he
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne, hnorm]
    exact ENNReal.ofReal_le_ofReal hr
  · exact fun k t x => second_sublevel_laplacian (g t) ρ ((k : ℝ) + 1) x
  · intro ε hε
    obtain ⟨N, hN⟩ := hsmallD ε hε
    exact ⟨N, fun k hk t ht => (hlap k t ht).2.trans (hN k hk).2⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
