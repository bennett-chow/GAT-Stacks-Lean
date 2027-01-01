/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignRecenter
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! # Quantitative centered-potential limits

The scalar identities are supplied separately from their consequences. This
module imposes bounds on actual fields, not pre-existing splitting witnesses.
-/
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
variable {α : Type*} {l : Filter α}

/-- An eventually bounded factor preserves convergence to zero. -/
theorem centeredLimit_bounded_mul_zero {a b : α → ℝ} {C : ℝ}
    (ha : ∀ᶠ i in l, |a i| ≤ C) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => a i * b i) l (𝓝 0) := by
  exact Filter.isBoundedUnder_le_mul_tendsto_zero
    (isBoundedUnder_of_eventually_le
      (by simpa only [Real.norm_eq_abs, Function.comp_apply] using ha)) hb

/-- A positive lower scale and an escaping potential force both denominator errors to vanish. -/
theorem centeredLimit_denominator_rates {Q f₀ : α → ℝ} {m : ℝ}
    (hm : 0 < m) (hQ : ∀ᶠ i in l, m ≤ Q i) (hf : Tendsto f₀ l atTop) :
    Tendsto (fun i => (Q i * f₀ i)⁻¹) l (𝓝 0) ∧
      Tendsto (fun i => (Real.sqrt (Q i * f₀ i))⁻¹) l (𝓝 0) := by
  have hlarge : Tendsto (fun i => Q i * f₀ i) l atTop := by
    apply tendsto_atTop_mono' l _ (hf.atTop_mul_const hm)
    filter_upwards [hQ, hf.eventually (eventually_ge_atTop 0)] with i hqi hfi
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hqi hfi
  exact ⟨tendsto_inv_atTop_zero.comp hlarge,
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlarge)⟩

/-- Bounded centered values give F/f₀→1 on any bounded time sequence. -/
theorem centeredLimit_potential_ratio_one
    {Q f₀ F U s : α → ℝ} {m C L n : ℝ}
    (hm : 0 < m) (hQ : ∀ᶠ i in l, m ≤ Q i) (hf : Tendsto f₀ l atTop)
    (hU : ∀ᶠ i in l, |U i| ≤ C) (hs : ∀ᶠ i in l, |s i| ≤ L)
    (hid : ∀ᶠ i in l, F i / f₀ i = 1 + U i / Real.sqrt (Q i * f₀ i) -
      n * s i / (2 * Q i * f₀ i)) :
    Tendsto (fun i => F i / f₀ i) l (𝓝 1) := by
  obtain ⟨hinv, hroot⟩ := centeredLimit_denominator_rates hm hQ hf
  have hu := centeredLimit_bounded_mul_zero hU hroot
  have ht := (centeredLimit_bounded_mul_zero hs hinv).const_mul (n / 2)
  have hout : Tendsto (fun i => 1 + U i / Real.sqrt (Q i * f₀ i) -
      n * s i / (2 * Q i * f₀ i)) l (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).add hu).sub ht using 1
    · funext i
      ring
    · simp
  apply hout.congr'
  exact hid.mono fun _ hi => hi.symm

/-- Bounded scalar and canonical shift factors make the exact gradient defect vanish. -/
theorem centeredLimit_gradient_sq_one
    {Q f₀ F θ R N : α → ℝ} {B C : ℝ}
    (hθ : ∀ᶠ i in l, |θ i| ≤ B) (hR : ∀ᶠ i in l, |R i| ≤ C)
    (hscale : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hF : Tendsto (fun i => F i / f₀ i) l (𝓝 1))
    (hid : ∀ᶠ i in l, N i = F i / f₀ i - (Q i / f₀ i) * (θ i ^ 2 * R i)) :
    Tendsto N l (𝓝 1) := by
  have hcoef : ∀ᶠ i in l, |θ i ^ 2 * R i| ≤ B ^ 2 * C := by
    filter_upwards [hθ, hR] with i hti hri
    have hB : 0 ≤ B := (abs_nonneg _).trans hti
    have hC : 0 ≤ C := (abs_nonneg _).trans hri
    rw [abs_mul, abs_pow]
    exact mul_le_mul ((sq_le_sq₀ (abs_nonneg _) hB).mpr hti) hri (abs_nonneg _) (sq_nonneg _)
  have he := centeredLimit_bounded_mul_zero hcoef hscale
  have he' : Tendsto (fun i => (Q i / f₀ i) * (θ i ^ 2 * R i)) l (𝓝 0) := by
    simpa only [mul_comm] using he
  have ht := hF.sub he'
  simp only [sub_zero] at ht
  exact ht.congr' (hid.mono fun _ hi => hi.symm)

section Canonical
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Actual bounded centered coordinates on arbitrary patch points force F/f₀→1. -/
theorem centeredLimit_canonical_potential_ratio_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (Q f₀ s : α → ℝ) (y : α → M)
    {m C L : ℝ} (hm : 0 < m) (hQ : ∀ i, m ≤ Q i)
    (hfpos : ∀ᶠ i in l, 0 < f₀ i) (hf : Tendsto f₀ l atTop)
    (hU : ∀ᶠ i in l, |localSignCenteredPotential hn (Q i) (f₀ i) (s i) (y i)| ≤ C)
    (hs : ∀ᶠ i in l, |s i| ≤ L) :
    Tendsto (fun i => scalarCanonicalPotential hn (s i / Q i) (y i) / f₀ i) l (𝓝 1) := by
  apply centeredLimit_potential_ratio_one (n := (Module.finrank ℝ E : ℝ)) hm
    (Filter.Eventually.of_forall hQ) hf hU hs
  filter_upwards [hfpos] with i hi
  exact localSign_potential_ratio_centered hn (hm.trans_le (hQ i)) hi (s i) (y i)

/-- The actual centered gradient has asymptotically unit length throughout a bounded patch. -/
theorem centeredLimit_canonical_gradient_sq_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (Q f₀ s : α → ℝ) (y : α → M)
    {m C L : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hQ : ∀ i, m ≤ Q i) (hfpos : ∀ᶠ i in l, 0 < f₀ i)
    (hs : ∀ i, |s i| ≤ L) (hforward : ∀ i, s i ≤ m / 2)
    (hratio : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hF : Tendsto (fun i => scalarCanonicalPotential hn (s i / Q i) (y i) / f₀ i) l (𝓝 1))
    (hR : ∀ᶠ i in l, metricScalarAt (localSignScaledMetric hn (Q i)
      (hm.trans_le (hQ i)) (s i)) (y i) ≤ C) :
    Tendsto (fun i => normGradSqFun (localSignScaledMetric hn (Q i)
      (hm.trans_le (hQ i)) (s i)) (localSignCenteredPotential hn (Q i) (f₀ i) (s i)) (y i))
      l (𝓝 1) := by
  let θ := fun i => 1 - s i / Q i
  let R := fun i => metricScalarAt (localSignScaledMetric hn (Q i)
    (hm.trans_le (hQ i)) (s i)) (y i)
  have htime (i : α) : s i < Q i := by have h1 := hQ i; have h2 := hforward i; linarith
  have hnon (i : α) : 0 ≤ R i := by
    dsimp only [R, localSignScaledMetric]
    rw [metricScalarAt_scaleMetric]
    exact mul_nonneg (inv_nonneg.mpr (hm.trans_le (hQ i)).le)
      (scalarCanonicalScalar_nonneg hn ((div_lt_one (hm.trans_le (hQ i))).mpr (htime i)) (y i))
  have hb : ∀ᶠ i in l, |θ i ^ 2 * R i| ≤ (1 + L / m) ^ 2 * C := by
    filter_upwards [hR] with i hi
    have hθ := localSign_shift_factor_bounds hm hL (hQ i) (hs i) (hforward i)
    have hθpos : 0 ≤ θ i := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hθ.1
    have hBpos : 0 ≤ 1 + L / m := by positivity
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hnon i))]
    exact mul_le_mul ((sq_le_sq₀ hθpos hBpos).mpr hθ.2) hi (hnon i) (sq_nonneg _)
  have hz := centeredLimit_bounded_mul_zero hb hratio
  have hout := hF.sub hz
  simp only [sub_zero] at hout
  apply hout.congr'
  filter_upwards [hfpos] with i hi
  rw [localSign_centered_gradient_sq hn (hm.trans_le (hQ i)) (htime i) hi (y i)]
  dsimp only [θ, R]
  field_simp [(hm.trans_le (hQ i)).ne', hi.ne']

end Canonical
end RicciFlow.VolumeDichotomy
