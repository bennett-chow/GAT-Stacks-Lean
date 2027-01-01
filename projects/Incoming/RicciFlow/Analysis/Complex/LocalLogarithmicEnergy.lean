/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SmoothLogNormCurvature
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic


/-!
# Local logarithmic energy

Actual real Euclidean gradient energy for the native smooth logarithmic curvature,
localized by compact tests in an arbitrary open set.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.ComplexDifferential

/-- The real coordinate direction underlying the standard complex basis. -/
def basisVector (n : ℕ) (j : Fin n) : Model n := EuclideanSpace.single j 1

/-- The complex diagonal trace with the native real alternating-form normalization. -/
def complexTrace {n : ℕ} (α : RealForm n 2) : ℝ :=
  ∑ j : Fin n, α ![basisVector n j, complexJ n (basisVector n j)]

/-- The squared norm of the actual real Riesz gradient. -/
def energyDensity {n : ℕ} (u : Model n → ℝ) (x : Model n) : ℝ :=
  ‖gradient u x‖ ^ 2

/-- The negative logarithm of the regularized weighted holomorphic norm. -/
def logPotential {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ)
    (ε : ℝ) (x : Model n) : ℝ := -Real.log (weightedNorm f ψ x + ε)

/-- The original negative logarithm, used off the holomorphic zero set. -/
def logLimit {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ) (x : Model n) : ℝ :=
  -Real.log (weightedNorm f ψ x)

/-- The positive curvature-remainder mass in the local energy estimate. -/
def positiveMass {n : ℕ} (χ : Model n → ℝ) (f : Model n → ℂ)
    (ψ : Model n → ℝ) (ε : ℝ) (x : Model n) : ℝ :=
  χ x ^ 2 * |logPotential f ψ ε x| * complexTrace (regularizedCurvature f ψ ε x)

/-- The absolute smooth-weight curvature mass in the local energy estimate. -/
def curvatureMass {n : ℕ} (χ : Model n → ℝ) (f : Model n → ℂ)
    (ψ : Model n → ℝ) (ε : ℝ) (x : Model n) : ℝ :=
  χ x ^ 2 * |logPotential f ψ ε x| * |complexTrace (ddC ψ x)|

/-- The actual cutoff-gradient mass in the local energy estimate. -/
def cutoffMass {n : ℕ} (χ : Model n → ℝ) (f : Model n → ℂ)
    (ψ : Model n → ℝ) (ε : ℝ) (x : Model n) : ℝ :=
  logPotential f ψ ε x ^ 2 * energyDensity χ x


private theorem fderiv_basis {n : ℕ} (u : Model n → ℝ) (x : Model n) (j : Fin n) :
    fderiv ℝ u x (basisVector n j) = (gradient u x j).re := by
  rw [← inner_gradient_left, PiLp.inner_apply]
  simp [basisVector, apply_ite Complex.re]

private theorem fderiv_Jbasis {n : ℕ} (u : Model n → ℝ) (x : Model n) (j : Fin n) :
    fderiv ℝ u x (complexJ n (basisVector n j)) = (gradient u x j).im := by
  rw [← inner_gradient_left, PiLp.inner_apply]
  simp [basisVector, complexJ_apply, apply_ite Complex.re]

/-- Actual real Hilbert energy in the complex orthonormal coordinate frame. -/
theorem energyDensity_eq_sum {n : ℕ} (u : Model n → ℝ) (x : Model n) :
    energyDensity u x = ∑ j : Fin n,
      ((fderiv ℝ u x (basisVector n j)) ^ 2 +
       (fderiv ℝ u x (complexJ n (basisVector n j))) ^ 2) := by
  simp only [energyDensity, EuclideanSpace.norm_sq_eq, fderiv_basis, fderiv_Jbasis]
  congr 1
  ext j
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The real Hessian trace is twice the native complex trace. -/
theorem two_complexTrace_ddC {n : ℕ} (u : Model n → ℝ) (x : Model n) :
    2 * complexTrace (ddC u x) = ∑ j : Fin n,
      ((fderiv ℝ (fderiv ℝ u) x (basisVector n j)) (basisVector n j) +
       (fderiv ℝ (fderiv ℝ u) x (complexJ n (basisVector n j)))
         (complexJ n (basisVector n j))) := by
  simp only [complexTrace, ddC_complex_diagonal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem inner_gradient_eq_sum {n : ℕ} (u v : Model n → ℝ) (x : Model n) :
    inner ℝ (gradient u x) (gradient v x) = ∑ j : Fin n,
      (fderiv ℝ u x (basisVector n j) * fderiv ℝ v x (basisVector n j) +
       fderiv ℝ u x (complexJ n (basisVector n j)) *
         fderiv ℝ v x (complexJ n (basisVector n j))) := by
  simp only [PiLp.inner_apply, fderiv_basis, fderiv_Jbasis]
  apply Finset.sum_congr rfl
  intro j _
  change (gradient v x j * (starRingEnd ℂ) (gradient u x j)).re = _
  simp [Complex.mul_re, mul_comm]

private theorem local_contDiff_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hs : tsupport u ⊆ Ω) : ContDiff ℝ ∞ u := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact hu.contDiffAt (hΩ.mem_nhds (hs hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right

private theorem local_fderiv_smooth {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (v : Model n) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ u x v) Ω := by
  intro x hx
  exact ((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by simp)).clm_apply
    contDiffAt_const |>.contDiffWithinAt

private theorem compact_directional_green {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u χ : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (v : Model n) :
    (∫ x, χ x * fderiv ℝ u x v) = - ∫ x, fderiv ℝ χ x v * u x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact compact_mul_integrable hΩ
      ((hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs) hu.continuousOn
  · exact compact_mul_integrable hΩ hχ.continuous hc hs
      (local_fderiv_smooth hΩ hu v).continuousOn
  · exact compact_mul_integrable hΩ hχ.continuous hc hs hu.continuousOn
  · intro x _
    exact hχ.differentiable (by simp) x
  · intro x hx
    exact (hu.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt (by simp)

private theorem local_gradient_continuous {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) : ContinuousOn (gradient u) Ω := by
  intro x hx
  have hd := (hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
  exact ((InnerProductSpace.toDual ℝ (Model n)).symm.continuous.continuousAt.comp
    hd.continuousAt).continuousWithinAt

private theorem local_second_smooth {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (v : Model n) :
    ContDiffOn ℝ ∞ (fun x => (fderiv ℝ (fderiv ℝ u) x v) v) Ω := by
  intro x hx
  have hd := (hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
  exact ((hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const |>.contDiffWithinAt

private theorem compact_directional_energy {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u χ : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (v : Model n) :
    Integrable (fun x => χ x ^ 2 * (fderiv ℝ u x v) ^ 2) ∧
    Integrable (fun x => χ x * u x * fderiv ℝ χ x v * fderiv ℝ u x v) ∧
    Integrable (fun x => χ x ^ 2 * u x * (fderiv ℝ (fderiv ℝ u) x v) v) ∧
    (∫ x, χ x ^ 2 * (fderiv ℝ u x v) ^ 2) =
      -2 * (∫ x, χ x * u x * fderiv ℝ χ x v * fderiv ℝ u x v) -
      (∫ x, χ x ^ 2 * u x * (fderiv ℝ (fderiv ℝ u) x v) v) := by
  have hD := (local_fderiv_smooth hΩ hu v).continuousOn
  have hDχ := (local_fderiv_smooth hΩ hχ.contDiffOn v).continuousOn
  have hH := (local_second_smooth hΩ hu v).continuousOn
  have hE : Integrable (fun x => χ x ^ 2 * (fderiv ℝ u x v) ^ 2) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      (hχ.continuous.continuousOn.mul (hD.pow 2)) using 1
    ext x
    dsimp
    ring
  have hB : Integrable (fun x => χ x * u x * fderiv ℝ χ x v * fderiv ℝ u x v) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hu.continuousOn.mul hDχ).mul hD) using 1
    ext x
    dsimp
    ring
  have hI : Integrable (fun x => χ x ^ 2 * u x * (fderiv ℝ (fderiv ℝ u) x v) v) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hu.continuousOn).mul hH) using 1
    ext x
    dsimp
    ring
  refine ⟨hE, hB, hI, ?_⟩
  let ζ : Model n → ℝ := fun x => χ x ^ 2 * u x
  have hζs : tsupport ζ ⊆ tsupport χ := by
    have he : ζ = fun x => χ x * (χ x * u x) := by funext x; dsimp [ζ]; ring
    rw [he]
    exact tsupport_mul_subset_left
  have hζ : ContDiff ℝ ∞ ζ := local_contDiff_of_tsupport hΩ
    ((hχ.contDiffOn.pow 2).mul hu) (hζs.trans hs)
  have hζc : HasCompactSupport ζ := hc.of_isClosed_subset (isClosed_tsupport _) hζs
  have hζD (x : Model n) : fderiv ℝ ζ x v =
      2 * χ x * fderiv ℝ χ x v * u x + χ x ^ 2 * fderiv ℝ u x v := by
    by_cases hx : x ∈ tsupport χ
    · have hu' := (hu.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt (by simp)
      have hχ' := (hχ.differentiable (by simp) x).hasFDerivAt
      have hh := ((hχ'.pow 2).mul hu'.hasFDerivAt).fderiv
      change fderiv ℝ ((fun y => χ y ^ 2) * u) x v = _
      rw [hh]
      simp
      ring
    · have hz : x ∉ tsupport ζ := fun h => hx (hζs h)
      rw [fderiv_of_notMem_tsupport ℝ hz, fderiv_of_notMem_tsupport ℝ hx,
        image_eq_zero_of_notMem_tsupport hx]
      simp
  have hessian (x : Model n) (hx : x ∈ Ω) :
      fderiv ℝ (fun y => fderiv ℝ u y v) x v =
        (fderiv ℝ (fderiv ℝ u) x v) v := by
    have hd := (hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
    rw [fderiv_clm_apply (hd.differentiableAt (by simp)) (differentiableAt_const _)]
    simp
  have hG := compact_directional_green hΩ (local_fderiv_smooth hΩ hu v)
    hζ hζc (hζs.trans hs) v
  have hleft : (fun x => ζ x * fderiv ℝ (fun y => fderiv ℝ u y v) x v) =
      fun x => χ x ^ 2 * u x * (fderiv ℝ (fderiv ℝ u) x v) v := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [hessian x (hs hx)]
    · simp [ζ, image_eq_zero_of_notMem_tsupport hx]
  rw [hleft] at hG
  have hright : (fun x => fderiv ℝ ζ x v * fderiv ℝ u x v) =
      fun x => 2 * (χ x * u x * fderiv ℝ χ x v * fderiv ℝ u x v) +
        χ x ^ 2 * (fderiv ℝ u x v) ^ 2 := by
    funext x
    rw [hζD]
    ring
  rw [hright, integral_add (hB.const_mul 2) hE, integral_const_mul] at hG
  linarith

/-- Green's identity with an actual compact test and only local smoothness. -/
theorem compact_green {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u χ : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Integrable (fun x => χ x ^ 2 * energyDensity u x) ∧
    Integrable (fun x => χ x * u x * inner ℝ (gradient χ x) (gradient u x)) ∧
    Integrable (fun x => χ x ^ 2 * u x * complexTrace (ddC u x)) ∧
    (∫ x, χ x ^ 2 * energyDensity u x) =
      -2 * (∫ x, χ x * u x * inner ℝ (gradient χ x) (gradient u x)) -
      2 * (∫ x, χ x ^ 2 * u x * complexTrace (ddC u x)) := by
  let e (v : Model n) (x : Model n) := χ x ^ 2 * (fderiv ℝ u x v) ^ 2
  let b (v : Model n) (x : Model n) := χ x * u x * fderiv ℝ χ x v * fderiv ℝ u x v
  let h (v : Model n) (x : Model n) := χ x ^ 2 * u x * (fderiv ℝ (fderiv ℝ u) x v) v
  have hd (v : Model n) := compact_directional_energy hΩ hu hχ hc hs v
  have heI (j : Fin n) : Integrable (fun x => e (basisVector n j) x +
      e (complexJ n (basisVector n j)) x) := (hd _).1.add (hd _).1
  have hbI (j : Fin n) : Integrable (fun x => b (basisVector n j) x +
      b (complexJ n (basisVector n j)) x) := (hd _).2.1.add (hd _).2.1
  have hhI (j : Fin n) : Integrable (fun x => h (basisVector n j) x +
      h (complexJ n (basisVector n j)) x) := (hd _).2.2.1.add (hd _).2.2.1
  have he (x : Model n) : χ x ^ 2 * energyDensity u x =
      ∑ j, (e (basisVector n j) x + e (complexJ n (basisVector n j)) x) := by
    simp only [energyDensity_eq_sum, Finset.mul_sum, mul_add, e]
  have hb (x : Model n) : χ x * u x * inner ℝ (gradient χ x) (gradient u x) =
      ∑ j, (b (basisVector n j) x + b (complexJ n (basisVector n j)) x) := by
    simp only [inner_gradient_eq_sum, Finset.mul_sum, mul_add, b, mul_assoc]
  have hh (x : Model n) : 2 * (χ x ^ 2 * u x * complexTrace (ddC u x)) =
      ∑ j, (h (basisVector n j) x + h (complexJ n (basisVector n j)) x) := by
    calc
      _ = χ x ^ 2 * u x * (2 * complexTrace (ddC u x)) := by ring
      _ = _ := by rw [two_complexTrace_ddC]; simp only [Finset.mul_sum, mul_add, h]
  have hEI : Integrable (fun x => χ x ^ 2 * energyDensity u x) := by
    simp_rw [he]
    exact integrable_finsetSum _ (fun j _ => heI j)
  have hBI : Integrable (fun x => χ x * u x * inner ℝ (gradient χ x) (gradient u x)) := by
    simp_rw [hb]
    exact integrable_finsetSum _ (fun j _ => hbI j)
  have hHI : Integrable (fun x => χ x ^ 2 * u x * complexTrace (ddC u x)) := by
    have h2 := (integrable_finsetSum Finset.univ (fun j _ => hhI j)).const_mul (1 / 2 : ℝ)
    convert h2 using 1
    ext x
    rw [← hh]
    ring
  refine ⟨hEI, hBI, hHI, ?_⟩
  have heq : (∫ x, χ x ^ 2 * energyDensity u x) =
      ∑ j, (∫ x, e (basisVector n j) x + e (complexJ n (basisVector n j)) x) := by
    simp_rw [he]
    exact integral_finsetSum _ (fun j _ => heI j)
  have hbq : (∫ x, χ x * u x * inner ℝ (gradient χ x) (gradient u x)) =
      ∑ j, (∫ x, b (basisVector n j) x + b (complexJ n (basisVector n j)) x) := by
    simp_rw [hb]
    exact integral_finsetSum _ (fun j _ => hbI j)
  have hhq : 2 * (∫ x, χ x ^ 2 * u x * complexTrace (ddC u x)) =
      ∑ j, (∫ x, h (basisVector n j) x + h (complexJ n (basisVector n j)) x) := by
    rw [← integral_const_mul]
    simp_rw [hh]
    exact integral_finsetSum _ (fun j _ => hhI j)
  rw [heq, hbq, hhq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_add (hd _).1 (hd _).1,
    integral_add (hd _).2.1 (hd _).2.1,
    integral_add (hd _).2.2.1 (hd _).2.2.1]
  have h1 := (hd (basisVector n j)).2.2.2
  have h2 := (hd (complexJ n (basisVector n j))).2.2.2
  linarith

private theorem continuous_complexTrace {n : ℕ} : Continuous (complexTrace (n := n)) := by
  unfold complexTrace
  exact continuous_finsetSum _ (fun _ _ => continuous_eval_const _)

/-- The complex diagonal trace preserves addition. -/
@[simp] theorem complexTrace_add {n : ℕ} (α β : RealForm n 2) :
    complexTrace (α + β) = complexTrace α + complexTrace β := by
  simp [complexTrace, Finset.sum_add_distrib]

/-- The complex diagonal trace preserves real scalar multiplication. -/
@[simp] theorem complexTrace_smul {n : ℕ} (c : ℝ) (α : RealForm n 2) :
    complexTrace (c • α) = c * complexTrace α := by
  simp [complexTrace, Finset.mul_sum]

/-- Smoothness of the genuine negative regularized log. -/
theorem contDiffOn_logPotential {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (logPotential f ψ ε) Ω :=
  (contDiffOn_log_weightedNorm_add hf hψ hε).neg

/-- The complex trace of the exact curvature remainder is nonnegative. -/
theorem complexTrace_regularizedCurvature_nonneg {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {ε : ℝ} (hε : 0 < ε)
    {x : Model n} (hx : x ∈ Ω) : 0 ≤ complexTrace (regularizedCurvature f ψ ε x) :=
  Finset.sum_nonneg fun j _ => regularizedCurvature_nonneg hΩ hf hψ hε hx (basisVector n j)

private theorem trace_logPotential {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ)
    (ε : ℝ) (x : Model n) :
    complexTrace (ddC (logPotential f ψ ε) x) =
      -complexTrace (regularizedCurvature f ψ ε x) +
      (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x) := by
  have he : logPotential f ψ ε = (-1 : ℝ) • (fun x => Real.log (weightedNorm f ψ x + ε)) := by
    ext x
    simp [logPotential]
  rw [he, ddC_smul, complexTrace_smul, regularizedCurvature, complexTrace_add,
    complexTrace_smul]
  ring

private theorem energy_tsupport_subset {n : ℕ} (u : Model n → ℝ) :
    tsupport (energyDensity u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport ℝ hn
  have he : energyDensity u x = 0 := by simp [energyDensity, gradient, hd]
  exact hx he

private theorem local_energy_continuous {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) : ContinuousOn (energyDensity u) Ω :=
  (local_gradient_continuous hΩ hu).norm.pow 2

private theorem regularized_mass_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → ℂ} {ψ χ : Model n → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    Integrable (positiveMass χ f ψ ε) ∧ Integrable (curvatureMass χ f ψ ε) ∧
    Integrable (cutoffMass χ f ψ ε) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      complexTrace (regularizedCurvature f ψ ε x)) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x)) := by
  have hℓ := (contDiffOn_logPotential hf hψ hε).continuousOn
  have hP := continuous_complexTrace.comp_continuousOn
    (contDiffOn_regularizedCurvature hΩ hf hψ hε).continuousOn
  have hR := continuous_complexTrace.comp_continuousOn (contDiffOn_ddC hΩ hψ).continuousOn
  have hr := (contDiffOn_weightedNorm hf hψ).continuousOn
  have hq : ContinuousOn (fun x => weightedNorm f ψ x / (weightedNorm f ψ x + ε)) Ω :=
    hr.div (hr.add continuousOn_const) fun x _ =>
      (add_pos_of_nonneg_of_pos (weightedNorm_nonneg f ψ x) hε).ne'
  have hP0 : Integrable (positiveMass χ f ψ ε) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hℓ.abs).mul hP) using 1
    ext x
    dsimp [positiveMass]
    ring
  have hR0 : Integrable (curvatureMass χ f ψ ε) := by
    convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hℓ.abs).mul hR.abs) using 1
    ext x
    dsimp [curvatureMass]
    ring
  have hC0 : Integrable (cutoffMass χ f ψ ε) := by
    have hEχ : Continuous (energyDensity χ) :=
      continuousOn_univ.mp (local_energy_continuous isOpen_univ hχ.contDiffOn)
    have hcE := hc.of_isClosed_subset (isClosed_tsupport _) (energy_tsupport_subset χ)
    convert compact_mul_integrable hΩ hEχ hcE ((energy_tsupport_subset χ).trans hs)
      (hℓ.pow 2) using 1
    ext x
    dsimp [cutoffMass]
    ring
  refine ⟨hP0, hR0, hC0, ?_, ?_⟩
  · convert compact_mul_integrable hΩ hχ.continuous hc hs
      ((hχ.continuous.continuousOn.mul hℓ).mul hP) using 1
    ext x
    dsimp
    ring
  · convert compact_mul_integrable hΩ hχ.continuous hc hs
      (((hχ.continuous.continuousOn.mul hℓ).mul hq).mul hR) using 1
    ext x
    dsimp
    ring

private theorem cross_young {n : ℕ} (a b : ℝ) (v w : Model n) :
    -2 * (a * b * inner ℝ v w) ≤ (a ^ 2 * ‖w‖ ^ 2) / 2 + 2 * b ^ 2 * ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖(a : ℝ) • w + (2 * b) • v‖
  rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self] at h
  simp only [ real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm v w] at h
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  nlinarith

private theorem neg_mul_fraction_le (u v q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -(u * q * v) ≤ |u| * |v| := by
  calc
    _ ≤ |u * q * v| := neg_le_abs _
    _ = |u| * q * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    _ ≤ |u| * 1 * |v| := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- Exact local logarithmic identity and the coefficient-four weighted-mass estimate. -/
theorem regularized_energy {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → ℂ} {ψ χ : Model n → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    (∀ x ∈ Ω, 0 ≤ complexTrace (regularizedCurvature f ψ ε x)) ∧
    Integrable (fun x => χ x ^ 2 * energyDensity (logPotential f ψ ε) x) ∧
    Integrable (positiveMass χ f ψ ε) ∧ Integrable (curvatureMass χ f ψ ε) ∧
    Integrable (cutoffMass χ f ψ ε) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      complexTrace (regularizedCurvature f ψ ε x)) ∧
    Integrable (fun x => χ x ^ 2 * logPotential f ψ ε x *
      (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x)) ∧
    Integrable (fun x => χ x * logPotential f ψ ε x *
      inner ℝ (gradient χ x) (gradient (logPotential f ψ ε) x)) ∧
    (∫ x, χ x ^ 2 * energyDensity (logPotential f ψ ε) x) =
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        complexTrace (regularizedCurvature f ψ ε x)) -
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x)) -
      2 * (∫ x, χ x * logPotential f ψ ε x *
        inner ℝ (gradient χ x) (gradient (logPotential f ψ ε) x)) ∧
    (∫ x, χ x ^ 2 * energyDensity (logPotential f ψ ε) x) ≤
      4 * ((∫ x, positiveMass χ f ψ ε x) + (∫ x, curvatureMass χ f ψ ε x) +
        (∫ x, cutoffMass χ f ψ ε x)) := by
  have hG := compact_green hΩ (contDiffOn_logPotential hf hψ hε) hχ hc hs
  obtain ⟨hP, hR, hC, hPi, hRi⟩ := regularized_mass_integrable hΩ hf hψ hχ hc hs hε
  have hpos (x : Model n) (hx : x ∈ Ω) :=
    complexTrace_regularizedCurvature_nonneg hΩ hf hψ hε hx
  have htrace : (fun x => χ x ^ 2 * logPotential f ψ ε x *
      complexTrace (ddC (logPotential f ψ ε) x)) =
      fun x => -(χ x ^ 2 * logPotential f ψ ε x * complexTrace (regularizedCurvature f ψ ε x)) +
        χ x ^ 2 * logPotential f ψ ε x *
          (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x) := by
    funext x
    rw [trace_logPotential]
    ring
  have heq := hG.2.2.2
  have hPiNeg : Integrable (fun x => -(χ x ^ 2 * logPotential f ψ ε x *
      complexTrace (regularizedCurvature f ψ ε x))) := hPi.neg
  rw [htrace, integral_add hPiNeg hRi, integral_neg] at heq
  have hid : (∫ x, χ x ^ 2 * energyDensity (logPotential f ψ ε) x) =
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x * complexTrace (regularizedCurvature f ψ ε x)) -
      2 * (∫ x, χ x ^ 2 * logPotential f ψ ε x *
        (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x)) -
      2 * (∫ x, χ x * logPotential f ψ ε x *
        inner ℝ (gradient χ x) (gradient (logPotential f ψ ε) x)) := by linarith
  refine ⟨hpos, hG.1, hP, hR, hC, hPi, hRi, hG.2.1, hid, ?_⟩
  have hpbound := integral_mono hPi hP (fun x => by
    by_cases hx : x ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) (hpos x (hs hx))
    · simp [positiveMass, image_eq_zero_of_notMem_tsupport hx])
  have hrbound := integral_mono hRi.neg hR (fun x => by
    have hr0 := weightedNorm_nonneg f ψ x
    have hd0 : 0 < weightedNorm f ψ x + ε := add_pos_of_nonneg_of_pos hr0 hε
    have hq0 : 0 ≤ weightedNorm f ψ x / (weightedNorm f ψ x + ε) := div_nonneg hr0 hd0.le
    have hq1 : weightedNorm f ψ x / (weightedNorm f ψ x + ε) ≤ 1 :=
      (div_le_one hd0).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left
      (neg_mul_fraction_le (logPotential f ψ ε x) (complexTrace (ddC ψ x)) _ hq0 hq1)
      (sq_nonneg (χ x))
    dsimp [curvatureMass]
    nlinarith only [hh])
  have hsumI : Integrable (fun x => χ x ^ 2 * energyDensity (logPotential f ψ ε) x / 2 +
      2 * cutoffMass χ f ψ ε x) := (hG.1.div_const 2).add (hC.const_mul 2)
  have hcross := integral_mono (hG.2.1.const_mul (-2)) hsumI (fun x => by
    simpa only [energyDensity, cutoffMass, mul_assoc] using
      cross_young (χ x) (logPotential f ψ ε x) (gradient χ x)
        (gradient (logPotential f ψ ε) x))
  rw [integral_const_mul, integral_add (hG.1.div_const 2) (hC.const_mul 2),
    integral_div, integral_const_mul] at hcross
  change (∫ x, -(χ x ^ 2 * logPotential f ψ ε x *
    (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) * complexTrace (ddC ψ x))) ≤ _ at hrbound
  rw [integral_neg] at hrbound
  linarith

private theorem gradient_neg_log_add {n : ℕ} {r : Model n → ℝ} {x : Model n}
    (hr : DifferentiableAt ℝ r x) (ε : ℝ) (hne : r x + ε ≠ 0) :
    gradient (fun y => -Real.log (r y + ε)) x = -(r x + ε)⁻¹ • gradient r x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (Model n)).symm
    (fderiv ℝ (-(fun y => Real.log (r y + ε))) x) = _
  rw [fderiv_neg, fderiv.log (hr.add_const ε) hne, fderiv_add_const]
  simp

/-- The actual regularized gradient converges to the actual gradient off the zero set. -/
theorem tendsto_gradient_logPotential {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → ℂ} {ψ : Model n → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {x : Model n} (hx : x ∈ Ω) (hfx : f x ≠ 0) :
    Tendsto (fun ε : ℝ => gradient (logPotential f ψ ε) x) (𝓝[>] (0 : ℝ))
      (𝓝 (gradient (logLimit f ψ) x)) := by
  have hr := ((contDiffOn_weightedNorm hf hψ).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hrne : weightedNorm f ψ x ≠ 0 :=
    mt (weightedNorm_eq_zero f ψ x).mp hfx
  have hrpos := lt_of_le_of_ne (weightedNorm_nonneg f ψ x) (Ne.symm hrne)
  have hzero : gradient (logLimit f ψ) x =
      -(weightedNorm f ψ x)⁻¹ • gradient (weightedNorm f ψ) x := by
    change gradient (fun y => -Real.log (weightedNorm f ψ y)) x = _
    simpa only [add_zero] using
      gradient_neg_log_add hr 0 (by simpa only [add_zero] using hrne)
  rw [hzero]
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun ε : ℝ => weightedNorm f ψ x + ε) (𝓝[>] (0 : ℝ))
      (𝓝 (weightedNorm f ψ x)) := by simpa using tendsto_const_nhds.add hId
  have ht : Tendsto (fun ε : ℝ => -(weightedNorm f ψ x + ε)⁻¹ • gradient (weightedNorm f ψ) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(weightedNorm f ψ x)⁻¹ • gradient (weightedNorm f ψ) x)) :=
    (hsum.inv₀ hrne).neg.smul tendsto_const_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gradient_neg_log_add hr ε (by have : 0 < ε := hε; positivity)).symm

private theorem nonneg_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hFn : ∀ k, Integrable (F k) μ)
    (hn : ∀ k x, 0 ≤ F k x) (hfn : ∀ x, 0 ≤ f x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hb : ∀ k, (∫ x, F k x ∂μ) ≤ C) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hFatou := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter ℕ))
    (f := fun k x => ENNReal.ofReal (F k x))
    (fun k => (hFn k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have he : (fun x => liminf (fun k => ENNReal.ofReal (F k x)) atTop) =ᵐ[μ]
      fun x => ENNReal.ofReal (f x) := by
    filter_upwards [ht] with x hx
    exact (ENNReal.continuous_ofReal.tendsto (f x) |>.comp hx).liminf_eq
  rw [lintegral_congr_ae he] at hFatou
  have hbd : ∀ k, (∫⁻ x, ENNReal.ofReal (F k x) ∂μ) ≤ ENNReal.ofReal C := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hFn k) (ae_of_all _ (hn k))]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have hlim : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C :=
    hFatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbd))
  have hfi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hfn)).mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg (hn 0)).trans (hb 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn)] at hlim
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlim

/-- Weighted mass bounds yield the uniform energy estimate and the original log's L² gradient. -/
theorem uniform_energy {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → ℂ} {ψ χ : Model n → ℝ} (hf : ContDiffOn ℂ ∞ f Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    {ε₀ C₁ C₂ C₃ : ℝ} (hε₀ : 0 < ε₀) (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (_hC₃ : 0 ≤ C₃)
    (hm : ∀ ε ∈ Ioc 0 ε₀, (∫ x, positiveMass χ f ψ ε x) ≤ C₁ ∧
      (∫ x, curvatureMass χ f ψ ε x) ≤ C₂ ∧ (∫ x, cutoffMass χ f ψ ε x) ≤ C₃) :
    (∀ ε ∈ Ioc 0 ε₀,
      (∫ x, χ x ^ 2 * energyDensity (logPotential f ψ ε) x) ≤ 4 * (C₁ + C₂ + C₃)) ∧
    (∀ x ∈ Ω, f x ≠ 0 → Tendsto (fun ε : ℝ => gradient (logPotential f ψ ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (gradient (logLimit f ψ) x))) ∧
    MemLp (fun x => χ x • gradient (logLimit f ψ) x) 2
      (volume.restrict (Ω ∩ {x | f x ≠ 0})) ∧
    (∫ x in Ω ∩ {x | f x ≠ 0}, χ x ^ 2 * energyDensity (logLimit f ψ) x) ≤
      4 * (C₁ + C₂ + C₃) := by
  have hReg (ε : ℝ) (hε : 0 < ε) := regularized_energy hΩ hf hψ hχ hc hs hε
  have hb (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) :
      (∫ x, χ x ^ 2 * energyDensity (logPotential f ψ ε) x) ≤ 4 * (C₁ + C₂ + C₃) := by
    have h := (hReg ε hε.1).2.2.2.2.2.2.2.2.2
    obtain ⟨h1, h2, h3⟩ := hm ε hε
    linarith
  have ht (x : Model n) (hx : x ∈ Ω) (hfx : f x ≠ 0) :=
    tendsto_gradient_logPotential hΩ hf hψ hx hfx
  refine ⟨hb, ht, ?_⟩
  let U : Set (Model n) := Ω ∩ {x | f x ≠ 0}
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hℓ : ContDiffOn ℝ ∞ (logLimit f ψ) U :=
    (((contDiffOn_weightedNorm hf hψ).mono inter_subset_left).log
      (fun x hx => mt (weightedNorm_eq_zero f ψ x).mp hx.2)).neg
  have hL : ContinuousOn (fun x => χ x • gradient (logLimit f ψ) x) U :=
    hχ.continuous.continuousOn.smul (local_gradient_continuous hU hℓ)
  have hE : ContinuousOn (fun x => χ x ^ 2 * energyDensity (logLimit f ψ) x) U :=
    (hχ.continuous.continuousOn.pow 2).mul (local_energy_continuous hU hℓ)
  let σ (k : ℕ) : ℝ := ε₀ / ((k : ℝ) + 1)
  have hσ (k : ℕ) : σ k ∈ Ioc 0 ε₀ := by
    constructor
    · dsimp [σ]; positivity
    · dsimp [σ]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hσlim : Tendsto σ atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [σ, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall (fun k => (hσ k).1)
  have hF (k : ℕ) : Integrable (fun x => χ x ^ 2 * energyDensity (logPotential f ψ (σ k)) x)
      (volume.restrict U) := (hReg (σ k) (hσ k).1).2.1.mono_measure Measure.restrict_le_self
  have hnn (v : Model n → ℝ) (x : Model n) : 0 ≤ χ x ^ 2 * energyDensity v x :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFt : ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun k => χ x ^ 2 * energyDensity (logPotential f ψ (σ k)) x)
        atTop (𝓝 (χ x ^ 2 * energyDensity (logLimit f ψ) x)) := by
    filter_upwards [self_mem_ae_restrict hU.measurableSet] with x hx
    exact tendsto_const_nhds.mul (((ht x hx.1 hx.2).comp hσlim).norm.pow 2)
  have hFb (k : ℕ) : (∫ x in U, χ x ^ 2 * energyDensity (logPotential f ψ (σ k)) x) ≤
      4 * (C₁ + C₂ + C₃) := by
    exact (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (hnn _)) (hReg (σ k) (hσ k).1).2.1).trans (hb (σ k) (hσ k))
  obtain ⟨hEi, hEb⟩ := nonneg_fatou (hE.aestronglyMeasurable hU.measurableSet) hF
    (fun k => hnn _) (hnn _) hFt hFb
  refine ⟨(memLp_two_iff_integrable_sq_norm (hL.aestronglyMeasurable hU.measurableSet)).mpr ?_, hEb⟩
  convert hEi using 1
  ext x
  simp [norm_smul, mul_pow, energyDensity]

end DifferentialGeometry.ComplexDifferential
