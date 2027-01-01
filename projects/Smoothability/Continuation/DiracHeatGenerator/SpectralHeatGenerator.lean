import Continuation.DiracHeatGenerator.HeatJointContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Heat evolution on the actual spectral graph domain

The graph vector is an existing Hilbert vector whose coefficients are the
original rates times the original input coefficients. The fundamental theorem
of calculus proves the strong heat equation without heat-trace summability.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The original heat family satisfies its integral equation on the actual
spectral graph domain, including zero modes, without any division by a rate. -/
theorem integral_spectralHeat_graph (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (u w : H)
    (hw : ∀ j, b.repr w j = (rate j : ℂ) * b.repr u j)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, b.spectralHeat rate hrate s.toNNReal w) =
      u - b.spectralHeat rate hrate t.toNNReal u := by
  have hcont : Continuous (fun s : ℝ => b.spectralHeat rate hrate s.toNNReal w) :=
    (b.spectralHeat_continuous rate hrate w).comp continuous_real_toNNReal
  apply b.repr.injective
  ext j
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, b.spectralHeat_repr,
    Real.coe_toNNReal t ht]
  have hmap := (innerSL ℂ (b j)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 t)
  change (∫ s in (0 : ℝ)..t, inner ℂ (b j) (b.spectralHeat rate hrate s.toNNReal w)) =
    inner ℂ (b j) (∫ s in (0 : ℝ)..t, b.spectralHeat rate hrate s.toNNReal w) at hmap
  rw [b.repr_apply_apply, ← hmap]
  let a : ℂ := b.repr u j
  let df (s : ℝ) : ℂ := (-rate j * Real.exp (-rate j * s)) • a
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-rate j * s) • a) (df s) s := by
    convert (((hasDerivAt_id s).const_mul (-rate j)).exp).smul_const a using 1 <;>
      simp only [df, id_eq, mul_comm, mul_one]
  have hdf : Continuous df := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hdf.intervalIntegrable (μ := volume) 0 t)
  have he : (∫ s in (0 : ℝ)..t, inner ℂ (b j) (b.spectralHeat rate hrate s.toNNReal w)) =
      -(∫ s in (0 : ℝ)..t, df s) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0 ≤ s := (Set.uIcc_of_le ht ▸ hs).1
    change inner ℂ (b j) (b.spectralHeat rate hrate s.toNNReal w) = -df s
    rw [← b.repr_apply_apply, b.spectralHeat_repr, Real.coe_toNNReal s hs0, hw]
    change (Real.exp (-rate j * s) : ℂ) * ((rate j : ℂ) * b.repr u j) =
      -(((-rate j * Real.exp (-rate j * s) : ℝ) : ℂ) * b.repr u j)
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [he, hFTC]
  change -((Real.exp (-rate j * t) : ℂ) * b.repr u j -
      (Real.exp (-rate j * 0) : ℂ) * b.repr u j) =
    b.repr u j - (Real.exp (-rate j * t) : ℂ) * b.repr u j
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  ring

/-- Strong positive-time differentiation on the actual graph domain. The
rate-weighted vector already lies in H; no exponential trace sum is needed. -/
theorem hasDerivAt_spectralHeat_of_graph (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (u w : H)
    (hw : ∀ j, b.repr w j = (rate j : ℂ) * b.repr u j)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => b.spectralHeat rate hrate s.toNNReal u)
      (-b.spectralHeat rate hrate t.toNNReal w) t := by
  have hcont : Continuous (fun s : ℝ => b.spectralHeat rate hrate s.toNNReal w) :=
    (b.spectralHeat_continuous rate hrate w).comp continuous_real_toNNReal
  have hh := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hd := (hasDerivAt_const t u).sub hh
  simp only [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change b.spectralHeat rate hrate s.toNNReal u =
    u - ∫ τ in (0 : ℝ)..s, b.spectralHeat rate hrate τ.toNNReal w
  rw [b.integral_spectralHeat_graph rate hrate u w hw hs.le, sub_sub_cancel]

end HilbertBasis
