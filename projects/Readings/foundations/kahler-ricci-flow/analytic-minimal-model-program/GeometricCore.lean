/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularLogVolume
import RicciFlow.Analysis.Elliptic.ResolvedTensorChart
import RicciFlow.Analysis.Elliptic.ResolutionCore
import RicciFlow.Analysis.Elliptic.VanishingPole
import RicciFlow.Analysis.Elliptic.FlatDeterminant
import Mathlib.Analysis.Matrix.PosDef

/-! # Normal coordinates and compactness supply the local trace hypotheses -/

open Filter Set Real Topology

namespace Matrix

open scoped Matrix ComplexOrder

/-- In a frame orthonormal for E and diagonal for G, the relative
eigenvalues are positive. The volume ratio uses the same frame for
both determinants, including their common factorial. -/
theorem PosDef.relative_volume {n : ℕ} {G E P : Matrix (Fin n) (Fin n) ℂ}
    {g : Fin n → ℝ} (pos : G.PosDef) (unit : Pᴴ * E * P = 1)
    (diag : Pᴴ * G * P = diagonal (fun i => (g i : ℂ))) :
    (∀ i, 0 < g i) ∧ (∏ i, g i) * E.topCoefficient = G.topCoefficient := by
  have inj : Function.Injective P.mulVec := by
    intro x y eq
    have h := congrArg (Pᴴ * E).mulVec eq
    simpa only [mulVec_mulVec, unit, one_mulVec] using h
  have pd := pos.conjTranspose_mul_mul_same inj
  rw [diag] at pd
  constructor
  · intro i
    simpa only [diagonal_apply_eq, Complex.ofReal_re, Complex.zero_re] using
      (Complex.lt_def.mp (pd.diag_pos (i := i))).1
  have h1 := congrArg det unit
  have h2 := congrArg det diag
  simp only [det_mul, det_one, det_diagonal, ← Complex.ofReal_prod] at h1 h2
  have hd : (↑(∏ i, g i) : ℂ) * E.det = G.det := by
    rw [← h2, show (Pᴴ.det * G.det * P.det) * E.det =
      G.det * (Pᴴ.det * E.det * P.det) by ring, h1, mul_one]
  have re := congrArg Complex.re hd
  rw [Complex.re_ofReal_mul] at re
  rw [topCoefficient, topCoefficient, ← re]
  ring

end Matrix

open scoped Matrix ComplexOrder

namespace MeasureTheory

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
  {d : ℕ} {κ : X → Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ}
  {Y : Type*} [TopologicalSpace Y] {η : X → Y} {n : ℕ}
  {u old : ℕ → X → ℝ} {h L : ℝ} {g : ℕ → X → Fin n → ℝ} {S : Set X} {δ : ℕ → ℝ}

/-- Take the logarithm only after recovering the positive pointwise
density. The ratio uses the smooth coefficient without any section
powers. Its value is unchanged by a common coordinate volume factor. -/
theorem HasDivisorWeights.log_ratio (data : HasDivisorWeights b ρ a)
    (x : Z) {t r f U V k : ℝ} (ht : 0 < t) (hr : 0 < r)
    (eq : f = r * sectionVolume b ρ a t x * exp ((U - V) / (2 * k))) :
    log f - log (r * b x) =
      1 / (2 * k) * (U - V) + ∑ i, a i * log (ρ i x + t) := by
  have hp (i) := add_pos_of_nonneg_of_pos (data.nonnegative i x) ht
  have pow (i) := rpow_pos_of_pos (hp i) (a i)
  have prod := Finset.prod_pos (s := Finset.univ) (fun i _ => pow i)
  have coeff := mul_pos hr (data.positive x)
  rw [eq, log_mul (mul_pos hr (data.smooth_positive ht x)).ne' (exp_pos _).ne', log_exp,
    sectionVolume, ← mul_assoc, log_mul coeff.ne' prod.ne', log_prod (fun i _ => (pow i).ne')]
  simp_rw [log_rpow (hp _)]
  ring

/-- At a fixed positive smoothing, the trace extends continuously on
a compact model. The extension may depend on the index. The function
r supplies the logarithmic pole on the regular locus. -/
def HasGeometricCore (η : X → Y) (κ : X → Z)
    (ρ : Fin d → Z → ℝ) (δ : ℕ → ℝ)
    (u old : ℕ → X → ℝ) (weight : X → ℝ) (h : ℝ) (g : ℕ → X → Fin n → ℝ) (S : Set X)
    (J : ℕ → X → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (W : Type) (_ : TopologicalSpace W) (j₀ : X → W) (T : ℕ → W → ℝ)
    (K : Set X) (w : ℕ → X → H) (r : Y → ℝ) (E : X → Matrix (Fin n) (Fin n) ℂ)
    (D : Fin d → ℝ) (A B c : ℝ),
    CompactSpace W ∧ Continuous j₀ ∧ IsCompact K ∧ S ⊆ K ∧
    Continuous r ∧ (∀ y, 0 < r y ↔ y ∈ range η) ∧ (∀ y, r y ≤ 1) ∧
    Continuous (fun x => (E x).topCoefficient) ∧ (∀ x, 0 < (E x).topCoefficient) ∧
    0 ≤ A ∧ (∀ i, 0 ≤ D i) ∧ 0 < c ∧
    ∀ j, Continuous (u j) ∧ (∀ x, w j x ≠ 0) ∧ Continuous (T j) ∧
      (∀ x, ‖w j x‖ ^ 2 = T j (j₀ x)) ∧
      (∀ x, Real.HasResolvedTensorChart (w j) D
        (fun i y => log (ρ i (κ y) + δ j)) (fun y => log (r (η y))) (u j) (old j)
        (fun y => log (J j y).topCoefficient - log (weight y))
        (δ j) (1 / (2 * h)) A B c x (g j x)) ∧
      ∀ x ∈ S, ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ * E x * P = 1 ∧
        Pᴴ * J j x * P = Matrix.diagonal (fun i => (g j x i : ℂ))

/-- No uniform bound on the solved trace or on the new potential
is used to obtain the hypotheses for the trace argument. -/
theorem HasGeometricCore.data [CompactSpace Z] [CompactSpace Y]
    {J : ℕ → X → Matrix (Fin n) (Fin n) ℂ} {weight : X → ℝ}
    (core : HasGeometricCore η κ ρ δ u old (fun x => weight x * b (κ x)) h g S J)
    (inc : IsInducing η)
    (cwgt : Continuous weight) (pwgt : ∀ x, 0 < weight x)
    (density : ∀ j x, (J j x).PosDef ∧
      (J j x).topCoefficient = weight x * sectionVolume b ρ a (δ j) (κ x) *
        exp ((u j x - old j x) / (2 * h)))
    (lift : IsRegularLift κ ρ) (data : HasDivisorWeights b ρ a)
    (small : ∀ j, δ j ∈ Ioc 0 1) (bound : ∀ j x, |old j x| ≤ L) (hh : 0 < h) :
    Real.HasCoreData u h g S := by
  obtain ⟨H, _, _, W, _, j₀, T, K, w, r, E₀, D, A, B, c, cw, cj, ck, sub, cr, reg, one,
    cref, pref, ha, hd, hc, all⟩ := core
  let v (x : X) := weight x / (E₀ x).topCoefficient
  have cv : Continuous v := cwgt.div cref fun x => (pref x).ne'
  have pv (x) : 0 < v x := div_pos (pwgt x) (pref x)
  obtain ⟨M, m, hm, maxs, mins⟩ := lift.section_bounds data ck
  obtain ⟨G, upper⟩ := lift.upper data cv pv ck small bound hh
  have pr (x) := (reg (η x)).mpr (mem_range_self x)
  have cl := (cr.comp inc.continuous).log (fun x => (pr x).ne')
  obtain ⟨E, lower⟩ := ck.bddBelow_image cl.continuousOn
  refine ⟨H, inferInstance, inferInstance, d, a, D, fun i => ρ i ∘ κ, δ,
    fun x => log (r (η x)), w,
    fun j x => log (v x * sectionVolume b ρ a (δ j) (κ x)) - old j x / (2 * h),
    A, B, c, max M (-E), m, G, ha, hd, hc, hm,
    fun i => (data.sections i).comp lift.continuous,
    fun i x => ⟨(maxs i x).1, (maxs i x).2.trans (le_max_left _ _)⟩,
    fun i x hx => mins i x (sub hx), small, cl, tendsto_log_cocompact inc cr reg,
    fun x => log_nonpos (pr x).le (one _), ?_, ?_⟩
  · intro x hx
    exact (neg_le.mpr (le_max_right _ _)).trans (lower (mem_image_of_mem _ (sub hx)))
  intro j
  obtain ⟨cu, nz, ct, trace, frame, det⟩ := all j
  have eq : (fun x => ‖w j x‖ ^ 2) = T j ∘ j₀ := funext trace
  have logvol (x) := data.log_ratio (κ x) (small j).1 (pwgt x) (density j x).2
  refine ⟨cu, nz, eq.symm ▸ ct.comp cj, ?_, fun x => (frame x).frame logvol (by positivity), ?_⟩
  · rw [eq]
    exact (isCompact_range ct).bddAbove.mono (range_comp_subset_range _ _)
  intro x hx
  obtain ⟨P, unit, diag⟩ := det x hx
  obtain ⟨positive, volume⟩ := (density j x).1.relative_volume unit diag
  have relative : ∏ i, g j x i = v x * sectionVolume b ρ a (δ j) (κ x) *
      exp ((u j x - old j x) / (2 * h)) := by
    unfold v
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (pref x).ne', volume,
      (density j x).2]
  refine ⟨positive, upper j x (sub hx), ?_⟩
  have pos := mul_pos (pv x) (data.smooth_positive (small j).1 (κ x))
  simp only [relative, sub_div]
  rw [sub_add_eq_add_sub, add_sub_assoc, exp_add, exp_log pos]

end MeasureTheory
