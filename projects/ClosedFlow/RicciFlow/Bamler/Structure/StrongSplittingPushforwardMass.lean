/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Scalar.LaplacianCompTwo
import RicciFlow.Bamler.Structure.StrongSplittingSecondMoment
import RicciFlow.Bamler.Structure.WeakSplittingSubband
import RicciFlow.Bamler.Structure.PotentialSublevelMass
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.Prop173Skeleton

/-! # Gaussian comparison for the pushforward of a strong splitting map

Bamler III, arXiv:2009.03243v2: a strong splitting map pushes the conjugate
heat kernel measure forward to an approximately Gaussian measure.

* `IsStrongSplittingMap.gaussHeat_duhamel`: Duhamel comparison for the Gaussian
  test functions `w ↦ exp (-|w - z|² / (4σ))` flowed by the Euclidean heat
  equation; the residual is the Gaussian Hessian paired with the Gram error.
* `IsStrongSplittingMap.gaussHeat_comparison` (T1): explicit comparison with the
  Gaussian value, anchored at the end of the `ε` band by the mean-zero condition
  and the second moment.
* `ClosedUnitRicciSource.square_sublevel_mass_ge` (T2): on a normalized closed row,
  uniform kernel mass of `y(t)⁻¹([-1/2,1/2]²) ∩ {f ≤ F₀}` for `t ∈ [-2,-1]`,
  with explicit constants; `NormalizedTwoSplitRows.eventually_square_sublevel_mass`
  is the sequence form of the hypothesis of
  `ClosedRowAttainedAreaOfKernelMassStatement`.

Only Gaussian test functions are used; their heat flow is explicit, so no
general Euclidean heat semigroup is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- The forward Euclidean heat flow, after time `τ`, of the Gaussian test
function `w ↦ exp (-|w - z|² / (4σ))` on `ℝᵏ` (heat equation `∂_τ = Δ`):
`(σ / (σ + τ)) ^ (k / 2) * exp (-|w - z|² / (4 (σ + τ)))`. At `τ = 0` it is
the test function itself, and at `w = 0` it is the average of the test
function against the centered Gaussian of covariance `2τ I`. -/
def gaussHeat (k : ℕ) (σ τ : ℝ) (z w : Fin k → ℝ) : ℝ :=
  Real.exp (-((k : ℝ) / 2) * Real.log ((σ + τ) / σ) -
    (4 * (σ + τ))⁻¹ * ∑ i, (w i - z i) * (w i - z i))

/-- Real bound for the heat residual of the Gaussian flow. -/
theorem gauss_residual_real_bound {k : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : σ ≤ τ)
    (w : Fin k → ℝ) (E : Fin k → Fin k → ℝ) :
    |Real.exp (-((k : ℝ) / 2) * Real.log (τ / σ) - (4 * τ)⁻¹ * ∑ i, w i * w i) *
        ((∑ i, E i i) / (2 * τ) - (∑ i, ∑ j, w i * w j * E i j) / (4 * τ ^ 2))| ≤
      3 / (2 * σ) * ∑ i, ∑ j, |E i j| := by
  have hτ0 : 0 < τ := hσ.trans_le hτ
  set Q := ∑ i, w i * w i with hQdef
  set N := ∑ i, ∑ j, |E i j| with hNdef
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hwi (i : Fin k) : w i * w i ≤ Q :=
    Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hww (i j : Fin k) : |w i| * |w j| ≤ Q := by
    have h1 := hwi i
    have h2 := hwi j
    have h3 := abs_mul_abs_self (w i)
    have h4 := abs_mul_abs_self (w j)
    nlinarith [sq_nonneg (|w i| - |w j|)]
  have hdiag : |∑ i, E i i| ≤ N :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => |E i j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hB : |∑ i, ∑ j, w i * w j * E i j| ≤ Q * N := by
    calc
      _ ≤ ∑ i, |∑ j, w i * w j * E i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |w i * w j * E i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, Q * |E i j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hww i j) (abs_nonneg _)
      _ = Q * N := by rw [hNdef, Finset.mul_sum]; simp only [Finset.mul_sum]
  set q := (4 * τ)⁻¹ * Q with hqdef
  have hq : 0 ≤ q := mul_nonneg (by positivity) hQ
  have hlog : 0 ≤ Real.log (τ / σ) :=
    Real.log_nonneg ((one_le_div hσ).mpr hτ)
  set ψ := Real.exp (-((k : ℝ) / 2) * Real.log (τ / σ) - q) with hψdef
  have hψ0 : 0 ≤ ψ := Real.exp_nonneg _
  have hψq : ψ ≤ Real.exp (-q) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ ((k : ℝ) / 2) * Real.log (τ / σ) := mul_nonneg (by positivity) hlog
    linarith
  have hψ1 : ψ ≤ 1 := hψq.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hqe : q * Real.exp (-q) ≤ 1 := by
    have h1 : q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
    calc
      q * Real.exp (-q) ≤ Real.exp q * Real.exp (-q) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hψQ : ψ * Q / (4 * τ ^ 2) ≤ 1 / τ := by
    have heq : ψ * Q / (4 * τ ^ 2) = ψ * q / τ := by
      rw [hqdef]; field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ hτ0.le
    calc
      ψ * q ≤ Real.exp (-q) * q := mul_le_mul_of_nonneg_right hψq hq
      _ ≤ 1 := by linarith [hqe]
  rw [abs_mul, abs_of_nonneg hψ0]
  have hX : |(∑ i, E i i) / (2 * τ) - (∑ i, ∑ j, w i * w j * E i j) / (4 * τ ^ 2)| ≤
      N / (2 * τ) + Q * N / (4 * τ ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ)]
      exact div_le_div_of_nonneg_right hdiag (by positivity)
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * τ ^ 2)]
      exact div_le_div_of_nonneg_right hB (by positivity)
  calc
    ψ * |(∑ i, E i i) / (2 * τ) - (∑ i, ∑ j, w i * w j * E i j) / (4 * τ ^ 2)| ≤
        ψ * (N / (2 * τ) + Q * N / (4 * τ ^ 2)) := mul_le_mul_of_nonneg_left hX hψ0
    _ = ψ * N / (2 * τ) + (ψ * Q / (4 * τ ^ 2)) * N := by ring
    _ ≤ 1 * N / (2 * τ) + (1 / τ) * N := by
      gcongr
    _ = 3 / (2 * τ) * N := by field_simp; ring
    _ ≤ 3 / (2 * σ) * N := by gcongr

/-- Real algebra of the Gaussian heat residual. -/
theorem gauss_bracket_identity {k : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (w L : Fin k → ℝ) (G : Fin k → Fin k → ℝ) :
    (-((k : ℝ) / 2) / τ + (∑ i, w i * w i) / (4 * τ ^ 2) -
        (4 * τ)⁻¹ * ∑ i, (L i * w i + w i * L i)) -
      (-(4 * τ)⁻¹ * ∑ i, (2 * w i * L i + 2 * G i i) +
        ((4 * τ)⁻¹) ^ 2 * ∑ i, ∑ j, 4 * w i * w j * G i j) =
      (∑ i, (G i i - if i = i then 1 else 0)) / (2 * τ) -
        (∑ i, ∑ j, w i * w j * (G i j - if i = j then 1 else 0)) / (4 * τ ^ 2) := by
  have h1 : ∑ i, (L i * w i + w i * L i) = 2 * ∑ i, w i * L i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (2 * w i * L i + 2 * G i i) =
      2 * ∑ i, w i * L i + 2 * ∑ i, G i i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, ∑ j, 4 * w i * w j * G i j = 4 * ∑ i, ∑ j, w i * w j * G i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ i, (G i i - if i = i then 1 else 0) = ∑ i, G i i - k := by
    simp only [ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h5 : ∑ i, ∑ j, w i * w j * (G i j - if i = j then 1 else 0) =
      ∑ i, ∑ j, w i * w j * G i j - ∑ i, w i * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1, h2, h3, h4, h5]
  field_simp
  ring

/-- Second-order Taylor bound from a one-sided bound on the second derivative. -/
theorem taylor_two_le {f f' f'' : ℝ → ℝ} {L : ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (hL : ∀ u, f'' u ≤ L) :
    f 1 - f 0 - f' 0 ≤ L / 2 := by
  have hφ : Antitone fun u => f' u - L * u := by
    apply antitone_of_deriv_nonpos
    · exact fun u => ((hf' u).sub ((hasDerivAt_id' u).const_mul L)).differentiableAt
    · intro u
      have hd : deriv (fun u => f' u - L * u) u = f'' u - L * 1 :=
        ((hf' u).sub ((hasDerivAt_id' u).const_mul L)).deriv
      rw [hd]
      linarith [hL u]
  have hξd (u : ℝ) : HasDerivAt (fun u => f u - f' 0 * u - L * u ^ 2 / 2)
      (f' u - f' 0 - L * u) u := by
    have h := ((hf u).sub ((hasDerivAt_id' u).const_mul (f' 0))).sub
      (((hasDerivAt_pow 2 u).const_mul L).div_const 2)
    convert h using 1
    simp only [Nat.cast_ofNat]
    ring
  have hξ : AntitoneOn (fun u => f u - f' 0 * u - L * u ^ 2 / 2) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun u _ => (hξd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hξd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hξd u).deriv]
      have h := hφ (le_of_lt hu)
      simp only [mul_zero, sub_zero] at h
      linarith
  have h := hξ (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  simp only [mul_zero, mul_one, sub_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h
  linarith

/-- Pointwise second-order Taylor bound for the Gaussian flow at the origin. -/
theorem gaussHeat_taylor_abs_le {k : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ)
    (z w : Fin k → ℝ) :
    |gaussHeat k σ τ z w - gaussHeat k σ τ z 0 -
        2 * (4 * (σ + τ))⁻¹ * gaussHeat k σ τ z 0 * ∑ i, z i * w i| ≤
      (4 * (σ + τ))⁻¹ * ∑ i, w i * w i := by
  set c := (4 * (σ + τ))⁻¹ with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  set α := -((k : ℝ) / 2) * Real.log ((σ + τ) / σ) with hα
  have hα0 : α ≤ 0 := by
    have hl : 0 ≤ Real.log ((σ + τ) / σ) :=
      Real.log_nonneg ((one_le_div hσ).mpr (by linarith))
    have : 0 ≤ ((k : ℝ) / 2) * Real.log ((σ + τ) / σ) := mul_nonneg (by positivity) hl
    rw [hα]; linarith
  set W := ∑ i, w i * w i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let P : ℝ → ℝ := fun u => ∑ i, (u * w i - z i) * (u * w i - z i)
  let P' : ℝ → ℝ := fun u => ∑ i, 2 * w i * (u * w i - z i)
  have hP (u : ℝ) : HasDerivAt P (P' u) u := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((((hasDerivAt_id' u).mul_const (w i)).sub_const (z i)).mul
        (((hasDerivAt_id' u).mul_const (w i)).sub_const (z i)))
    convert h using 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hP' (u : ℝ) : HasDerivAt P' (2 * W) u := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((((hasDerivAt_id' u).mul_const (w i)).sub_const (z i)).const_mul (2 * w i))
    convert h using 1
    rw [hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hP0 (u : ℝ) : 0 ≤ P u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hCS (u : ℝ) : P' u ^ 2 ≤ 4 * W * P u := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => u * w i - z i)
    have e1 : P' u = 2 * ∑ i, w i * (u * w i - z i) := by
      simp only [P', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, w i ^ 2 = W := Finset.sum_congr rfl fun i _ => sq (w i)
    have e3 : ∑ i, (u * w i - z i) ^ 2 = P u := Finset.sum_congr rfl fun i _ => sq _
    rw [e2, e3] at h
    rw [e1, mul_pow]
    nlinarith [h]
  let e : ℝ → ℝ := fun u => Real.exp (α - c * P u)
  let f' : ℝ → ℝ := fun u => e u * (-c * P' u)
  let f'' : ℝ → ℝ := fun u => e u * (-c * P' u) * (-c * P' u) + e u * (-c * (2 * W))
  have hf (u : ℝ) : HasDerivAt e (f' u) u := by
    have h := (((hP u).const_mul c).const_sub α).exp
    convert h using 1
    simp only [f', e]
    ring
  have hf' (u : ℝ) : HasDerivAt f' (f'' u) u := (hf u).mul ((hP' u).const_mul (-c))
  have he0 (u : ℝ) : 0 ≤ e u := Real.exp_nonneg _
  have he1 (u : ℝ) : e u ≤ Real.exp (-(c * P u)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hxe (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
    have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
    calc
      x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hup (u : ℝ) : f'' u ≤ 2 * c * W := by
    have hneg : e u * (-c * (2 * W)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (he0 u) (by nlinarith)
    have hsq : e u * (-c * P' u) * (-c * P' u) = c ^ 2 * (e u * P' u ^ 2) := by ring
    have h1 : e u * P' u ^ 2 ≤ Real.exp (-(c * P u)) * (4 * W * P u) :=
      mul_le_mul (he1 u) (hCS u) (sq_nonneg _) (Real.exp_nonneg _)
    have h2 : c * (Real.exp (-(c * P u)) * (4 * W * P u)) ≤ 4 * W * Real.exp (-1) := by
      have := hxe (c * P u)
      nlinarith
    have h3 : c ^ 2 * (e u * P' u ^ 2) ≤ c * (4 * W * Real.exp (-1)) := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      nlinarith
    have h4 : c * (4 * W * Real.exp (-1)) ≤ 2 * c * W := by
      nlinarith [mul_nonneg hc0.le hW0]
    simp only [f'']
    linarith
  have hlow (u : ℝ) : -f'' u ≤ 2 * c * W := by
    have he : e u ≤ 1 := (he1 u).trans (Real.exp_le_one_iff.mpr
      (by nlinarith [hP0 u]))
    have hsq : 0 ≤ e u * (-c * P' u) * (-c * P' u) := by
      rw [mul_assoc]; exact mul_nonneg (he0 u) (mul_self_nonneg _)
    have h1 : e u * (c * (2 * W)) ≤ 1 * (c * (2 * W)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    have h2 : e u * (-c * (2 * W)) = -(e u * (c * (2 * W))) := by ring
    simp only [f'']
    linarith
  have hT1 := taylor_two_le hf hf' hup
  have hT2 := taylor_two_le (f := fun u => -e u) (f' := fun u => -f' u)
    (f'' := fun u => -f'' u) (fun u => (hf u).neg) (fun u => (hf' u).neg) hlow
  have hE1 : e 1 = gaussHeat k σ τ z w := by
    simp only [e, P, one_mul, gaussHeat, hα, hc]
  have hE0 : e 0 = gaussHeat k σ τ z 0 := by
    simp only [e, P, zero_mul, gaussHeat, hα, hc, Pi.zero_apply]
  have hF0 : f' 0 = 2 * c * gaussHeat k σ τ z 0 * ∑ i, z i * w i := by
    simp only [f', P', ← hE0, zero_mul, zero_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← hF0, ← hE1, ← hE0, abs_le]
  constructor <;> linarith

/-- Anchor estimate: for centered coordinates, the expectation of the Gaussian
flow differs from its value at the origin by at most the second moment
divided by `4 (σ + τ)`. -/
theorem integral_gaussHeat_sub_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ) (z : Fin k → ℝ)
    (w : Fin k → X → ℝ) (hw : ∀ i, Integrable (w i) μ)
    (hw2 : ∀ i, Integrable (fun x => w i x * w i x) μ)
    (hG : Integrable (fun x => gaussHeat k σ τ z (fun i => w i x)) μ)
    (hmean : ∀ i, ∫ x, w i x ∂μ = 0) :
    |(∫ x, gaussHeat k σ τ z (fun i => w i x) ∂μ) - gaussHeat k σ τ z 0| ≤
      (4 * (σ + τ))⁻¹ * ∑ i, ∫ x, w i x * w i x ∂μ := by
  set G0 := gaussHeat k σ τ z 0
  set c := (4 * (σ + τ))⁻¹
  set l := 2 * c * G0
  have hzi : ∀ i ∈ Finset.univ, Integrable (fun x => z i * w i x) μ :=
    fun i _ => (hw i).const_mul (z i)
  have hlinI : Integrable (fun x => l * ∑ i, z i * w i x) μ :=
    (integrable_finsetSum _ hzi).const_mul l
  have hlin : (∫ x, l * ∑ i, z i * w i x ∂μ) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ hzi]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  have hh : Integrable (fun x => gaussHeat k σ τ z (fun i => w i x) - G0 -
      l * ∑ i, z i * w i x) μ := (hG.sub (integrable_const G0)).sub hlinI
  have heq : (∫ x, gaussHeat k σ τ z (fun i => w i x) - G0 - l * ∑ i, z i * w i x ∂μ) =
      (∫ x, gaussHeat k σ τ z (fun i => w i x) ∂μ) - G0 := by
    rw [integral_sub (f := fun x => gaussHeat k σ τ z (fun i => w i x) - G0)
      (g := fun x => l * ∑ i, z i * w i x) (hG.sub (integrable_const G0)) hlinI, hlin, sub_zero,
      integral_sub (f := fun x => gaussHeat k σ τ z (fun i => w i x)) (g := fun _ => G0)
        hG (integrable_const G0), integral_const, probReal_univ, one_smul]
  have hsumI : ∀ i ∈ Finset.univ, Integrable (fun x => w i x * w i x) μ := fun i _ => hw2 i
  rw [← heq]
  calc
    _ ≤ ∫ x, |gaussHeat k σ τ z (fun i => w i x) - G0 - l * ∑ i, z i * w i x| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, c * ∑ i, w i x * w i x ∂μ := by
      refine integral_mono hh.abs ((integrable_finsetSum _ hsumI).const_mul c) fun x => ?_
      exact gaussHeat_taylor_abs_le hσ hτ z (fun i => w i x)
    _ = c * ∑ i, ∫ x, w i x * w i x ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ hsumI]

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The heat residual of the Gaussian flow composed with a heat-type map is
bounded by the Gram error: the Hessian-of-`u` terms cancel exactly. -/
theorem gaussHeat_comp_residual_le (g : ℝ → SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → ℝ → M → ℝ) {σ t s : ℝ} (z : Fin k → ℝ) (x : M)
    (hσ : 0 < σ) (hts : t ≤ s) (hsm : ∀ i, ContMDiff I 𝓘(ℝ) 2 (u i s))
    (hheat : ∀ i, HasDerivAt (fun r => u i r x) (sliceLaplacian g s (u i s) x) s) :
    |deriv (fun r => gaussHeat k σ (r - t) z (fun i => u i r x)) s -
        sliceLaplacian g s (fun y => gaussHeat k σ (s - t) z (fun i => u i s y)) x| ≤
      3 / (2 * σ) * ∑ i, ∑ j, |(g s).inner x (gradientFun (g s) (u i s) x)
        (gradientFun (g s) (u j s) x) - (if i = j then 1 else 0)| := by
  set τ := σ + (s - t) with hτdef
  have hτ : σ ≤ τ := by rw [hτdef]; linarith
  have hτ0 : 0 < τ := hσ.trans_le hτ
  set L : Fin k → ℝ := fun i => sliceLaplacian g s (u i s) x with hL
  set w : Fin k → ℝ := fun i => u i s x - z i with hw
  set G : Fin k → Fin k → ℝ := fun i j => (g s).inner x (gradientFun (g s) (u i s) x)
    (gradientFun (g s) (u j s) x) with hG
  set Q := ∑ i, w i * w i with hQ
  set A := -((k : ℝ) / 2) * Real.log (τ / σ) - (4 * τ)⁻¹ * Q with hA
  have hQd : HasDerivAt (fun r => ∑ i, (u i r x - z i) * (u i r x - z i))
      (∑ i, (L i * w i + w i * L i)) s :=
    HasDerivAt.fun_sum fun i _ => ((hheat i).sub_const (z i)).mul ((hheat i).sub_const (z i))
  have hlin : HasDerivAt (fun r => σ + (r - t)) 1 s :=
    ((hasDerivAt_id' s).sub_const t).const_add σ
  have hlogd : HasDerivAt (fun r => Real.log ((σ + (r - t)) / σ)) ((1 / σ) / (τ / σ)) s :=
    (hlin.div_const σ).log (div_pos hτ0 hσ).ne'
  have hinvd : HasDerivAt (fun r => (4 * (σ + (r - t)))⁻¹) (-(4 * 1) / (4 * τ) ^ 2) s :=
    (hlin.const_mul 4).inv (by positivity)
  have hexp := ((hlogd.const_mul (-((k : ℝ) / 2))).sub (hinvd.mul hQd)).exp
  have hD : deriv (fun r => gaussHeat k σ (r - t) z (fun i => u i r x)) s =
      Real.exp A * (-((k : ℝ) / 2) / τ + Q / (4 * τ ^ 2) -
        (4 * τ)⁻¹ * ∑ i, (L i * w i + w i * L i)) := by
    change deriv (fun r => Real.exp (-((k : ℝ) / 2) * Real.log ((σ + (r - t)) / σ) -
      (4 * (σ + (r - t)))⁻¹ * ∑ i, (u i r x - z i) * (u i r x - z i))) s = _
    refine hexp.deriv.trans ?_
    have hQ' : ∑ i, (u i s x - z i) * (u i s x - z i) = Q := rfl
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hQ', ← hτdef, ← hA]
    congr 1
    field_simp
    ring_nf
  have hlap := laplacian_exp_sub_mul_coordSqDist (g s) z hsm
    (-((k : ℝ) / 2) * Real.log (τ / σ)) (4 * τ)⁻¹ x
  have hlap' : sliceLaplacian g s (fun y => gaussHeat k σ (s - t) z (fun i => u i s y)) x =
      Real.exp A * (-(4 * τ)⁻¹ * ∑ i, (2 * w i * L i + 2 * G i i) +
        ((4 * τ)⁻¹) ^ 2 * ∑ i, ∑ j, 4 * w i * w j * G i j) := hlap
  rw [hD, hlap', ← mul_sub, gauss_bracket_identity hτ0.ne' w L G]
  simpa only [ite_true] using gauss_residual_real_bound (k := k) hσ hτ w
    (fun i j => G i j - if i = j then 1 else 0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Joint smoothness of the Gaussian flow composed with a smooth map. -/
theorem gaussHeat_comp_contMDiffOn {k : ℕ} {y : Fin k → ℝ → M → ℝ} {σ t : ℝ} {V : Set ℝ}
    (z : Fin k → ℝ) (hσ : 0 < σ) (hV : ∀ s ∈ V, t ≤ s)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i)) (V ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry fun s x => gaussHeat k σ (s - t) z (fun i => y i s x)) (V ×ˢ univ) := by
  have htime (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f V) :
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1) (V ×ˢ univ) :=
    fun p hp => (hf p.1 hp.1).comp_contMDiffWithinAt contMDiffWithinAt_fst (fun q hq => hq.1)
  have hpos : ∀ s ∈ V, 0 < σ + (s - t) := fun s hs => by linarith [hV s hs]
  have hlin : ContDiffOn ℝ ∞ (fun s : ℝ => σ + (s - t)) V :=
    contDiffOn_const.add (contDiffOn_id.sub contDiffOn_const)
  have h1 := htime (fun s => -((k : ℝ) / 2) * Real.log ((σ + (s - t)) / σ))
    (contDiffOn_const.mul ((hlin.div_const σ).log fun s hs => (div_pos (hpos s hs) hσ).ne'))
  have h2 := htime (fun s => (4 * (σ + (s - t)))⁻¹)
    ((contDiffOn_const.mul hlin).inv fun s hs => by positivity [hpos s hs])
  have h3 : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ∑ i, (y i p.1 p.2 - z i) * (y i p.1 p.2 - z i)) (V ×ˢ univ) :=
    _root_.contMDiffOn_finsetSum fun i _ => ((hy i).sub contMDiffOn_const).mul
      ((hy i).sub contMDiffOn_const)
  have h4 := h1.sub (h2.mul h3)
  exact fun p hp => Real.contDiff_exp.comp_contMDiffWithinAt (h4 p hp)

/-- An integral is bounded by the integral of an integrable majorant. -/
theorem integral_le_of_le_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} (hh : Integrable h μ) (h0 : ∀ x, 0 ≤ h x) (hfh : ∀ x, f x ≤ h x) :
    (∫ x, f x ∂μ) ≤ ∫ x, h x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hh hfh
  · rw [integral_undef hf]
    exact integral_nonneg h0

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Duhamel comparison: along a strong splitting map, the conjugate
expectation of the Gaussian flow changes by at most the integrated Gram
error times `3 / (2σ)`. -/
theorem IsStrongSplittingMap.gaussHeat_duhamel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T δ r : ℝ}
    {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T δ r p y)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r)
    {t d : ℝ} (hst : splittingStart T δ r ≤ t) (htd : t ≤ d) (hd : d ≤ splittingEnd T δ r)
    {σ : ℝ} (hσ : 0 < σ) (z : Fin k → ℝ) :
    |(∫ x, gaussHeat k σ (d - t) z (fun i => y i d x) ∂conjugateKernelMeasure g K T p d) -
        ∫ x, gaussHeat k σ 0 z (fun i => y i t x) ∂conjugateKernelMeasure g K T p t| ≤
      3 / (2 * σ) * ∑ i, ∑ j, ∫ s in t..d, ∫ x,
        |(g s).inner x (gradientFun (g s) (y i s) x) (gradientFun (g s) (y j s) x) -
          (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p s := by
  obtain ⟨hord, hterm⟩ := splitting_time_order (T := T) hδ hδ1 hr
  set s₀ := splittingStart T δ r
  set d₀ := splittingEnd T δ r
  let ν := fun s => conjugateKernelMeasure g K T p s
  let ψ := fun s x => gaussHeat k σ (s - t) z (fun i => y i s x)
  let P := fun (i j : Fin k) (s : ℝ) (x : M) =>
    |(g s).inner x (gradientFun (g s) (y i s) x) (gradientFun (g s) (y j s) x) -
      (if i = j then 1 else 0)|
  let F := fun s => ∫ x, ψ s x ∂ν s
  let B := fun s => 3 / (2 * σ) * ∑ i, ∑ j, ∫ x, P i j s x ∂ν s
  have hsub : Icc t d ⊆ Icc s₀ d₀ := Icc_subset_Icc hst hd
  have htime : Icc s₀ d₀ ⊆ Icc a T := fun q hq => ⟨ha.trans hq.1, hq.2.trans hterm.le⟩
  have haT : a < T := ha.trans_lt (hord.trans hterm)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ψ) (Icc t d ×ˢ univ) :=
    gaussHeat_comp_contMDiffOn z hσ (fun s hs => hs.1)
      (fun i => (hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hP (i j : Fin k) : ContinuousOn (Function.uncurry (P i j)) (Icc s₀ d₀ ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric (y i) (y j)
      (hy.smooth i) (hy.smooth j)).sub continuousOn_const).abs
  have hFc : ContinuousOn F (Icc t d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p (hsub.trans htime) ψ hψ.continuousOn
  have hPc (i j : Fin k) : ContinuousOn (fun s => ∫ x, P i j s x ∂ν s) (Icc t d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p (hsub.trans htime) (P i j)
      ((hP i j).mono (prod_mono hsub Subset.rfl))
  have hBc : ContinuousOn B (Icc t d) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => hPc i j)
  have hV : Ioo t d ⊆ Ioo a T := fun q hq =>
    ⟨ha.trans_lt (hst.trans_lt hq.1), (hq.2.trans_le hd).trans hterm⟩
  have hderiv (s : ℝ) (hs : s ∈ Ioo t d) : HasDerivAt F
      (∫ x, deriv (fun r => ψ r x) s - sliceLaplacian g s (ψ s) x ∂ν s) s :=
    conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hV hs hTb p
      (hψ.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hpoint (s : ℝ) (hs : s ∈ Ioo t d) (x : M) :
      |deriv (fun r => ψ r x) s - sliceLaplacian g s (ψ s) x| ≤
        3 / (2 * σ) * ∑ i, ∑ j, P i j s x := by
    have hs' : s ∈ Icc s₀ d₀ := hsub (Ioo_subset_Icc_self hs)
    have hso : s ∈ Ioo s₀ d₀ := ⟨hst.trans_lt hs.1, hs.2.trans_le hd⟩
    exact gaussHeat_comp_residual_le g y z x hσ hs.1.le
      (fun i => (splitting_component_contMDiff (hy.smooth i) hs').of_le (by norm_num))
      (fun i => (hy.heat i s hs' x).hasDerivAt (Icc_mem_nhds hso.1 hso.2))
  have hBint (s : ℝ) (hs : s ∈ Ioo t d) :
      Integrable (fun x => 3 / (2 * σ) * ∑ i, ∑ j, P i j s x) (ν s) ∧
        (∫ x, 3 / (2 * σ) * ∑ i, ∑ j, P i j s x ∂ν s) = B s := by
    have hs' : s ∈ Icc s₀ d₀ := hsub (Ioo_subset_Icc_self hs)
    have hint (i j : Fin k) : Integrable (P i j s) (ν s) := by
      have hc : Continuous (P i j s) := (hP i j).comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => ⟨hs', mem_univ x⟩)
      let _ : IsProbabilityMeasure (ν s) := hK.isProbabilityMeasure_conjugate
        (ha.trans hs'.1) (hs'.2.trans hterm.le) hTb p
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨(integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hint i j).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint i j]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun j _ => hint i j
  have hnonneg (s : ℝ) (x : M) : 0 ≤ 3 / (2 * σ) * ∑ i, ∑ j, P i j s x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hup (s : ℝ) (hs : s ∈ Ioo t d) :
      (∫ x, deriv (fun r => ψ r x) s - sliceLaplacian g s (ψ s) x ∂ν s) ≤ B s := by
    rw [← (hBint s hs).2]
    exact integral_le_of_le_integrable (hBint s hs).1 (hnonneg s)
      (fun x => (le_abs_self _).trans (hpoint s hs x))
  have hlow (s : ℝ) (hs : s ∈ Ioo t d) :
      -(∫ x, deriv (fun r => ψ r x) s - sliceLaplacian g s (ψ s) x ∂ν s) ≤ B s := by
    rw [← (hBint s hs).2, ← integral_neg]
    exact integral_le_of_le_integrable (hBint s hs).1 (hnonneg s)
      (fun x => (neg_le_abs _).trans (hpoint s hs x))
  have hBi : IntegrableOn B (Icc t d) volume := hBc.integrableOn_Icc
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le htd hFc
    (fun s hs => (hderiv s hs).hasDerivWithinAt) hBi hup
  have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le htd hFc.neg
    (fun s hs => (hderiv s hs).neg.hasDerivWithinAt) hBi hlow
  have hBeq : (∫ s in t..d, B s) = 3 / (2 * σ) * ∑ i, ∑ j, ∫ s in t..d, ∫ x, P i j s x ∂ν s := by
    have hii (i j : Fin k) : IntervalIntegrable (fun s => ∫ x, P i j s x ∂ν s) volume t d :=
      (hPc i j).intervalIntegrable_of_Icc htd
    have hii' (i : Fin k) : IntervalIntegrable (fun s => ∑ j, ∫ x, P i j s x ∂ν s) volume t d :=
      (continuousOn_finsetSum _ fun j _ => hPc i j).intervalIntegrable_of_Icc htd
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (f := fun i s => ∑ j, ∫ x, P i j s x ∂ν s) fun i _ => hii' i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_finsetSum (f := fun j s => ∫ x, P i j s x ∂ν s)
      fun j _ => hii i j
  have hF0 : F t = ∫ x, gaussHeat k σ 0 z (fun i => y i t x) ∂ν t := by
    simp only [F, ψ, sub_self]
  change |F d - ∫ x, gaussHeat k σ 0 z (fun i => y i t x) ∂ν t| ≤ _
  rw [← hF0, abs_le]
  change F d - F t ≤ _ at h1
  change -F d - -F t ≤ _ at h2
  constructor <;> linarith

/-- **Gaussian comparison (T1).** For a strong splitting map with tolerance
`δ ≤ ε / 4` and any time `t` of the `ε` band, the conjugate expectation of the
Gaussian test function `w ↦ exp (-|w - z|² / (4σ))` of `y(t)` is within
`3 k² δ r² / (2σ) + 3 k ε r² / (4σ)` of its Gaussian value after the elapsed
time `T - ε r² - t` to the end of the band. -/
theorem IsStrongSplittingMap.gaussHeat_comparison
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 4) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    {σ : ℝ} (hσ : 0 < σ) (z : Fin k → ℝ) :
    |(∫ x, gaussHeat k σ 0 z (fun i => y i t x)
        ∂conjugateKernelMeasure S.base.metric K T p t) -
        gaussHeat k σ (splittingEnd T ε r - t) z 0| ≤
      3 * (k : ℝ) ^ 2 * δ * r ^ 2 / (2 * σ) + 3 * (k : ℝ) * ε * r ^ 2 / (4 * σ) := by
  set g := S.base.metric
  set d := splittingEnd T ε r with hd
  have hδ1 : δ < 1 := by linarith [hε.2]
  have hδε' : δ ≤ ε := by linarith [hε.1]
  obtain ⟨hord, hterm⟩ := splitting_time_order (T := T) hδ hδ1 hr
  obtain ⟨hεord, hεterm⟩ := splitting_time_order (T := T) hε.1 hε.2 hr
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε') (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε' (sq_nonneg r)) T
  have hst : splittingStart T δ r ≤ t := hstart.trans ht.1
  have htd : t ≤ d := ht.2
  have hdband : d ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := ⟨hst.trans htd, hend⟩
  have hduh := hy.gaussHeat_duhamel hK hg ha hTb hδ hδ1 hr hst htd hend hσ z
  have hgram (i j : Fin k) := (hy.isWeakSplittingMap hδ hδ1 hr).gram_integral_le_subband
    hK hg ha hTb hδ hδ1 hr hst htd hend i j
  have hsum : (∑ i : Fin k, ∑ j : Fin k, ∫ s in t..d, ∫ x,
      |(g s).inner x (gradientFun (g s) (y i s) x) (gradientFun (g s) (y j s) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p s) ≤
      (k : ℝ) ^ 2 * (δ * r ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, δ * r ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hgram i j
      _ = (k : ℝ) ^ 2 * (δ * r ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hduh' : |(∫ x, gaussHeat k σ (d - t) z (fun i => y i d x)
      ∂conjugateKernelMeasure g K T p d) -
      ∫ x, gaussHeat k σ 0 z (fun i => y i t x) ∂conjugateKernelMeasure g K T p t| ≤
      3 * (k : ℝ) ^ 2 * δ * r ^ 2 / (2 * σ) := by
    refine hduh.trans ?_
    calc
      _ ≤ 3 / (2 * σ) * ((k : ℝ) ^ 2 * (δ * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  -- the anchor at the end of the `ε` band
  have hdT : d ≤ T := hεterm.le
  let _ : IsProbabilityMeasure (conjugateKernelMeasure g K T p d) :=
    hK.isProbabilityMeasure_conjugate (ha.trans hdband.1) hdT hTb p
  have hyc (i : Fin k) : Continuous (y i d) :=
    (splitting_component_contMDiff (hy.smooth i) hdband).continuous
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f (conjugateKernelMeasure g K T p d) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hτ : 0 ≤ d - t := sub_nonneg.mpr htd
  have hGc : Continuous fun x => gaussHeat k σ (d - t) z (fun i => y i d x) := by
    unfold gaussHeat
    fun_prop
  have hanchor := integral_gaussHeat_sub_abs_le hσ hτ z (fun i => y i d) (fun i => hint (hyc i))
    (fun i => hint ((hyc i).mul (hyc i))) (hint hGc) (fun i => hy.mean i d hdband)
  have hmom (i : Fin k) : (∫ x, y i d x * y i d x ∂conjugateKernelMeasure g K T p d) ≤
      3 * ε * r ^ 2 := by
    have h := hy.second_moment_small hS hK hg ha hTb hflow hcarrier hδ hε hδε hr
      ⟨hεord.le, le_rfl⟩ i
    have hsq : (∫ x, y i d x * y i d x ∂conjugateKernelMeasure g K T p d) =
        ∫ x, y i d x ^ 2 ∂conjugateKernelMeasure g K T p d := by
      simp only [sq]
    have hTd : T - d = ε * r ^ 2 := by rw [hd, splittingEnd]; ring
    rw [hsq]
    have := (abs_le.mp h).2
    rw [hTd] at this
    linarith
  have hmoms : (∑ i, ∫ x, y i d x * y i d x ∂conjugateKernelMeasure g K T p d) ≤
      (k : ℝ) * (3 * ε * r ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin k, 3 * ε * r ^ 2 := Finset.sum_le_sum fun i _ => hmom i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (4 * (σ + (d - t)))⁻¹ ≤ (4 * σ)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have hanchor' : |(∫ x, gaussHeat k σ (d - t) z (fun i => y i d x)
      ∂conjugateKernelMeasure g K T p d) - gaussHeat k σ (d - t) z 0| ≤
      3 * (k : ℝ) * ε * r ^ 2 / (4 * σ) := by
    refine hanchor.trans ?_
    have hm0 : 0 ≤ ∑ i, ∫ x, y i d x * y i d x ∂conjugateKernelMeasure g K T p d :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun x => mul_self_nonneg _
    calc
      _ ≤ (4 * σ)⁻¹ * ((k : ℝ) * (3 * ε * r ^ 2)) :=
        mul_le_mul hc hmoms hm0 (by positivity)
      _ = _ := by field_simp
  have htri := abs_sub_le
    (∫ x, gaussHeat k σ 0 z (fun i => y i t x) ∂conjugateKernelMeasure g K T p t)
    (∫ x, gaussHeat k σ (d - t) z (fun i => y i d x) ∂conjugateKernelMeasure g K T p d)
    (gaussHeat k σ (d - t) z 0)
  rw [abs_sub_comm] at hduh'
  linarith

end Manifold

section Rows

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Tolerance threshold for the central square mass bound. -/
def pushforwardSquareTolerance : ℝ := 1 / 10 ^ 8

/-- Potential cutoff for the central square mass bound in dimension `n`. -/
def pushforwardSquarePotentialCutoff (n : ℕ) : ℝ := 2 * n + 130

/-- The kernel mass constant for the central square. -/
def pushforwardSquareMass : ℝ := 1 / 4096

theorem exp_neg_sixtyfour_le : Real.exp (-64) ≤ 1 / 83521 := by
  have h16 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have h64 : Real.exp 64 = Real.exp 16 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hp : (83521 : ℝ) ≤ Real.exp 64 := by
    rw [h64]
    calc
      (83521 : ℝ) = 17 ^ 4 := by norm_num
      _ ≤ Real.exp 16 ^ 4 := by gcongr
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp

/-- **Central square mass (T2), single row.** On a closed row with pole time `0`,
a strong splitting pair and almost selfsimilarity at a tolerance
`δ ≤ 10⁻⁸`, every time `t ∈ [-2, -1]` gives conjugate kernel mass at least
`1 / 4096` to the points whose two coordinates lie in `[-1/2, 1/2]` and whose
potential is at most `2n + 130`. -/
theorem ClosedUnitRicciSource.square_sublevel_mass_ge
    (X : ClosedUnitRicciSource.{u} E) [NeZero (Module.finrank ℝ E)] (htime : X.time = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ pushforwardSquareTolerance)
    (ha : X.kernelStart ≤ splittingStart 0 δ 1)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hself : IsAlmostSelfsimilar X.data.S X.kernel 0 δ 1 X.data.basepoint)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) :
    ENNReal.ofReal pushforwardSquareMass ≤
      conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
        {x | y 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ y 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
          kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤
            pushforwardSquarePotentialCutoff (Module.finrank ℝ E)} := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  have hδ' : δ ≤ 1 / 10 ^ 8 := hδ₀
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  set ε := 4 * δ with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hδε : δ ≤ ε / 4 := by rw [hεdef]; linarith
  have hδ1 : δ < 1 := by linarith
  obtain ⟨hord, hterm⟩ := splitting_time_order (T := 0) hδ hδ1 one_pos
  have hflowδ : Ioo (splittingStart 0 δ 1) 0 ⊆ X.domain.regular :=
    (Ioo_subset_Ioo_left ha).trans hflow
  have hcarrierδ : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ X.domain.carrier :=
    (Icc_subset_Icc ha hterm.le).trans hcarrier
  have hεinv : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε.1]; linarith
  have htε : t ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith [ht.1, ht.2]
  set σ : ℝ := 1 / 1024 with hσdef
  have hσ : 0 < σ := by norm_num
  have hT1 := hy.gaussHeat_comparison X.data.isSolution hK hg ha le_rfl hflowδ hcarrierδ
    hδ hε hδε one_pos htε hσ 0
  set ν := conjugateKernelMeasure S.base.metric K 0 p t
  set d := splittingEnd 0 ε 1 with hd
  have hdt : d - t ≤ 2 := by
    simp only [hd, splittingEnd, one_pow, mul_one, zero_sub]; linarith [ht.1]
  have hdt0 : 0 ≤ d - t := by
    simp only [hd, splittingEnd, one_pow, mul_one, zero_sub]; linarith [ht.2]
  have hval : gaussHeat 2 σ (d - t) 0 0 = σ / (σ + (d - t)) := by
    have hpos : 0 < (σ + (d - t)) / σ := by positivity
    unfold gaussHeat
    simp only [Pi.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero, Nat.cast_ofNat]
    rw [div_self two_ne_zero, neg_one_mul, Real.exp_neg, Real.exp_log hpos, inv_div]
  have hval' : 1 / 2049 ≤ gaussHeat 2 σ (d - t) 0 0 := by
    rw [hval, le_div_iff₀ (by positivity), hσdef]
    linarith
  have hT1' : 1 / 2049 - 12288 * δ ≤ ∫ x, gaussHeat 2 σ 0 0 (fun i => y i t x) ∂ν := by
    have h := (abs_le.mp hT1).1
    have herr : 3 * ((2 : ℕ) : ℝ) ^ 2 * δ * 1 ^ 2 / (2 * σ) +
        3 * ((2 : ℕ) : ℝ) * ε * 1 ^ 2 / (4 * σ) = 12288 * δ := by
      rw [hσdef, hεdef]; norm_num; ring
    rw [herr] at h
    linarith
  -- the square and the Gaussian test function
  let B : Set X.data.M := {x | y 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
    y 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  have htband : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    have hs : splittingStart 0 δ 1 ≤ splittingStart 0 ε 1 :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ (by linarith))
        (by norm_num)) 0
    have he : splittingEnd 0 ε 1 ≤ splittingEnd 0 δ 1 :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) 0
    exact ⟨hs.trans htε.1, htε.2.trans he⟩
  have hyc (i : Fin 2) : Continuous (y i t) :=
    (splitting_component_contMDiff (hy.smooth i) htband).continuous
  have hBm : MeasurableSet B :=
    (isClosed_Icc.preimage (hyc 0)).inter (isClosed_Icc.preimage (hyc 1)) |>.measurableSet
  have hat : a ≤ t := ha.trans htband.1
  have ht0 : t < 0 := by linarith [ht.2]
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat ht0.le le_rfl p
  have hpoint (x : X.data.M) : gaussHeat 2 σ 0 0 (fun i => y i t x) ≤
      B.indicator (fun _ => (1 : ℝ)) x + Real.exp (-64) := by
    have hG : gaussHeat 2 σ 0 0 (fun i => y i t x) =
        Real.exp (-(256 * (y 0 t x * y 0 t x + y 1 t x * y 1 t x))) := by
      unfold gaussHeat
      simp only [Pi.zero_apply, sub_zero, add_zero, Fin.sum_univ_two, hσdef]
      norm_num
    rw [hG]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have h0 := mul_self_nonneg (y 0 t x)
      have h1 := mul_self_nonneg (y 1 t x)
      have : Real.exp (-(256 * (y 0 t x * y 0 t x + y 1 t x * y 1 t x))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (-64)]
    · rw [indicator_of_notMem hx, zero_add]
      apply Real.exp_le_exp.mpr
      have hq : 1 / 4 ≤ y 0 t x * y 0 t x + y 1 t x * y 1 t x := by
        simp only [B, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hx
        rcases hx with (h | h) | (h | h) <;>
          nlinarith [mul_self_nonneg (y 0 t x), mul_self_nonneg (y 1 t x)]
      linarith
  have hGc : Continuous fun x => gaussHeat 2 σ 0 0 (fun i => y i t x) := by
    unfold gaussHeat
    have := hyc 0
    have := hyc 1
    fun_prop
  have hint : (∫ x, gaussHeat 2 σ 0 0 (fun i => y i t x) ∂ν) ≤ ν.real B + Real.exp (-64) := by
    have hI : Integrable (fun x => B.indicator (fun _ => (1 : ℝ)) x + Real.exp (-64)) ν :=
      ((integrable_const (1 : ℝ)).indicator hBm).add (integrable_const _)
    calc
      _ ≤ ∫ x, B.indicator (fun _ => (1 : ℝ)) x + Real.exp (-64) ∂ν :=
        integral_mono (hGc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hI hpoint
      _ = ν.real B + Real.exp (-64) := by
        rw [integral_add ((integrable_const (1 : ℝ)).indicator hBm) (integrable_const _),
          integral_indicator_const (1 : ℝ) hBm, integral_const, probReal_univ, one_smul,
          smul_eq_mul, mul_one]
  -- the potential sublevel
  have ht2 : t ∈ Icc (splittingStart 0 (1 / 2) 1) (splittingEnd 0 (1 / 2) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> norm_num <;> linarith [ht.1, ht.2]
  have hsub := hself.kernelPotential_sublevel_inter_mass_ge X.data.isSolution hK hg ha le_rfl
    hflow (by linarith : δ ≤ 1 / 2) ht2 B (pushforwardSquarePotentialCutoff (Module.finrank ℝ E))
  have htail : Real.exp ((Module.finrank ℝ E : ℝ) + 1 -
      pushforwardSquarePotentialCutoff (Module.finrank ℝ E) / 2) = Real.exp (-64) := by
    congr 1; unfold pushforwardSquarePotentialCutoff; ring
  have hsub' : ν.real B - Real.exp (-64) ≤ ν.real (B ∩
      {x | kernelPotential S.base.metric K t 0 p x ≤
        pushforwardSquarePotentialCutoff (Module.finrank ℝ E)}) := by
    rw [← htail]; exact hsub
  have hset : {x | y 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ y 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤
        pushforwardSquarePotentialCutoff (Module.finrank ℝ E)} =
      B ∩ {x | kernelPotential S.base.metric K t 0 p x ≤
        pushforwardSquarePotentialCutoff (Module.finrank ℝ E)} := by
    ext x; simp only [B, mem_ofPred_eq, mem_inter_iff, and_assoc]; rfl
  have he := exp_neg_sixtyfour_le
  rw [hset, ← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  unfold pushforwardSquareMass
  linarith

/-- **T2, quantified form.** Constants depending only on the dimension. -/
theorem ClosedUnitRicciSource.exists_square_sublevel_mass [NeZero (Module.finrank ℝ E)] :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ F₀ m₀ : ℝ, 0 < m₀ ∧
      ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
      X.time = 0 → 0 < δ → δ ≤ δ₀ → X.kernelStart ≤ splittingStart 0 δ 1 →
      Icc X.kernelStart 0 ⊆ X.domain.regular →
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
      IsAlmostSelfsimilar X.data.S X.kernel 0 δ 1 X.data.basepoint →
      ∀ t ∈ Icc (-2 : ℝ) (-1), ENNReal.ofReal m₀ ≤
        conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
          {x | y 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ y 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
            kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ F₀} :=
  ⟨pushforwardSquareTolerance, by unfold pushforwardSquareTolerance; norm_num,
    pushforwardSquarePotentialCutoff (Module.finrank ℝ E), pushforwardSquareMass,
    by unfold pushforwardSquareMass; norm_num,
    fun X _ _ htime hδ hδ₀ ha hJ hy hself _ ht =>
      X.square_sublevel_mass_ge htime hδ hδ₀ ha hJ hy hself ht⟩

/-- **Sequence wrapper.** Normalized four-dimensional rows give, on a tail,
the kernel-mass hypothesis of `ClosedRowAttainedAreaOfKernelMassStatement`
with `T = Ioo (-2) (-1)`. -/
theorem NormalizedTwoSplitRows.eventually_square_sublevel_mass {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (hdim : Module.finrank ℝ E = 4)
    (h : NormalizedTwoSplitRows A X δ y) :
    ∃ F₀ m₀ : ℝ, 0 < m₀ ∧ ∀ᶠ i in atTop, ∃ T : Set ℝ, T ⊆ Ioo (-2 : ℝ) (-1) ∧
      ENNReal.ofReal (1 / 2) ≤ volume T ∧
      ∀ t ∈ T, ENNReal.ofReal m₀ ≤ conjugateKernelMeasure (X i).data.S.base.metric
        (X i).kernel 0 (X i).data.basepoint t {x | y i 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
          y i 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤
            F₀} := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine ⟨pushforwardSquarePotentialCutoff (Module.finrank ℝ E), pushforwardSquareMass,
    by unfold pushforwardSquareMass; norm_num, ?_⟩
  have htol : 0 < pushforwardSquareTolerance := by unfold pushforwardSquareTolerance; norm_num
  filter_upwards [h.tolerance_tendsto.eventually (gt_mem_nhds htol)] with i hi
  refine ⟨Ioo (-2 : ℝ) (-1), Subset.rfl, ?_, fun t ht => ?_⟩
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have hrow := (X i).square_sublevel_mass_ge (h.time_eq i) (h.tolerance_pos i) hi.le
      (h.kernel_start i) (by simpa only [h.time_eq i] using h.regular i) (h.split i)
      (h.selfsimilar i) (Ioo_subset_Icc_self ht)
    exact hrow

/-- Tail form for the `∀ i` hypothesis of `ClosedRowAttainedAreaOfKernelMassStatement`:
after a shift `N` (and `NormalizedTwoSplitRows.shift`), the mass bound holds on
every row. -/
theorem NormalizedTwoSplitRows.exists_shift_square_sublevel_mass {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (hdim : Module.finrank ℝ E = 4)
    (h : NormalizedTwoSplitRows A X δ y) :
    ∃ F₀ m₀ : ℝ, 0 < m₀ ∧ ∃ N : ℕ, ∀ i, ∃ T : Set ℝ, T ⊆ Ioo (-2 : ℝ) (-1) ∧
      ENNReal.ofReal (1 / 2) ≤ volume T ∧
      ∀ t ∈ T, ENNReal.ofReal m₀ ≤ conjugateKernelMeasure (X (i + N)).data.S.base.metric
        (X (i + N)).kernel 0 (X (i + N)).data.basepoint t
        {x | y (i + N) 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
          y (i + N) 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
          kernelPotential (X (i + N)).data.S.base.metric (X (i + N)).kernel t 0
            (X (i + N)).data.basepoint x ≤ F₀} := by
  obtain ⟨F₀, m₀, hm₀, hev⟩ := h.eventually_square_sublevel_mass hdim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨F₀, m₀, hm₀, N, fun i => hN (i + N) (Nat.le_add_left N i)⟩

end Rows

end RicciFlow.Bamler.Structure
