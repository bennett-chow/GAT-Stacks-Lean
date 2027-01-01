/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Boundary flux for the inner cutoff on the regular part

In Bamler III v2, Lemma 'Lem_eta_r_on_RR' and equation
'eq_int_by_parts_triangle', spatial integration by parts differentiates the
singular cutoff once. With codimension four its spacetime sublevel volume
is at most a constant times r³ on each fixed outer window, by taking the
loss in that lemma to be one. This absorbs the order r⁻² flux.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The two spatial fluxes after integration by parts and the time cutoff
term. Here E is the localized energy and v is the conjugate density. -/
theorem regularHeat_singular_cutoff_flux_bound
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (x : M) (E v χ : M → ℝ) (χt : ℝ) {r B K : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : |E x| ≤ B) (hv : |v x| ≤ B)
    (hDE : Real.sqrt (normGradSqFun g E x) ≤ K / r)
    (hDv : Real.sqrt (normGradSqFun g v x) ≤ K / r)
    (hDχ : Real.sqrt (normGradSqFun g χ x) ≤ K / r) (hχt : |χt| ≤ K / r ^ 2) :
    |E x * g.inner x (gradientFun g v x) (gradientFun g χ x) -
      v x * g.inner x (gradientFun g E x) (gradientFun g χ x) - E x * v x * χt| ≤
      (2 * B * K ^ 2 + B ^ 2 * K) / r ^ 2 := by
  let gradFlux (f : M → ℝ) := g.inner x (gradientFun g f x) (gradientFun g χ x)
  have spatial (f : M → ℝ) (hf : Real.sqrt (normGradSqFun g f x) ≤ K / r) :
      |gradFlux f| ≤ (K/r) * (K/r) := by
    apply (Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _).trans
    exact mul_le_mul hf hDχ (Real.sqrt_nonneg _) (div_nonneg hK hr.le)
  have product (u f : M → ℝ) (hu : |u x| ≤ B) (hf : Real.sqrt (normGradSqFun g f x) ≤ K / r) :
      |u x * gradFlux f| ≤ B * ((K/r) * (K/r)) := by
    rw [abs_mul]
    exact mul_le_mul hu (spatial f hf) (abs_nonneg _) hB
  have timeTerm : |E x * v x * χt| ≤ (B*B) * (K/r ^ 2) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hE hv (abs_nonneg _) hB) hχt (abs_nonneg _) (mul_nonneg hB hB)
  calc
    _ ≤ (|E x * gradFlux v| + |v x * gradFlux E|) + |E x * v x * χt| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (product E v hE hDv) (product v E hv hDE)) timeTerm
    _ = (2 * B * K ^ 2 + B ^ 2 * K) / r ^ 2 := by field_simp; ring

/-- The integral of the three boundary terms vanishes on any family of
inner shells satisfying the cubic spacetime volume bound. No choice of
coordinates on the union of those shells is needed. -/
theorem regularHeat_singular_flux_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : ℕ → Set X) (flux : ℕ → X → ℝ)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (h0 : Tendsto r atTop (𝓝 0))
    {B V : ℝ} (hB : 0 ≤ B) (hfin : ∀ᶠ n in atTop, μ (A n) < ⊤)
    (hvol : ∀ᶠ n in atTop, μ.real (A n) ≤ V * (r n) ^ 3)
    (hflux : ∀ᶠ n in atTop, ∀ x ∈ A n, |flux n x| ≤ B / (r n) ^ 2) :
    Tendsto (fun n => ∫ x in A n, flux n x ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using (tendsto_const_nhds (x := B*V)).mul h0)
  filter_upwards [hfin, hvol, hflux] with n hn hv hf
  calc
    _ ≤ B / (r n) ^ 2 * μ.real (A n) :=
      norm_setIntegral_le_of_norm_le_const hn (fun x hx => by
        simpa only [Real.norm_eq_abs] using hf x hx)
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (div_nonneg hB (sq_nonneg _))
    _ = B * V * r n := by field_simp [(hr n).ne']

end RicciFlow.VolumeDichotomy
