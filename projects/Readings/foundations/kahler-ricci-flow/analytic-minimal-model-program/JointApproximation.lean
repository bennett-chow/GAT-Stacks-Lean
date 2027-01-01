/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviIntegration
import RicciFlow.Analysis.Distribution.JointCurrent

/-! # Almost positive smooth potentials and continuous joint currents

Control the potential and the lower error on each compact set. No convergence
of the first or second derivatives is needed. The approximants can depend on
the direction and may vary in the imaginary parameter.
-/

open Filter Function Set
open scoped ContDiff Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ} {J : E → E}
  {b : E → E → ℝ} {u : E → ℝ → ℝ}

omit [BorelSpace E] in
private theorem reorder {f : E × ℝ × ℝ → ℝ}
    (hf : Integrable f (μ.prod (volume.prod volume))) :
    (∫ r, ∫ x, (∫ q, f (x, r, q)) ∂μ) = ∫ p, f p ∂μ.prod (volume.prod volume) := by
  have m := measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure ℝ)
  have h := m.integrable_comp_of_integrable hf
  rw [← m.integral_comp' f]
  exact ((integral_prod _ h).trans (integral_prod_symm _ h.integral_prod_left)).symm

private theorem nonneg_error {I B : ℝ} (h : ∀ δ : ℝ, 0 < δ → 0 ≤ I + δ * B) :
    0 ≤ I := by
  have t : Tendsto (fun δ : ℝ => I + δ * B) (𝓝[>] 0) (𝓝 I) := by
    have t₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t₀.mul_const B).const_add I
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun δ hδ => h δ hδ)

/-- A compact-by-compact approximation criterion for joint positivity.
Smooth functions are extended outside the testing region, with no estimates
required there. The direction is fixed before the tolerance is chosen. -/
theorem HasPositiveJointCurrent.of_smooth_approximation (hu : Continuous (uncurry u))
    (hb : ∀ v, Continuous (fun x => b x v))
    (approx : ∀ K : Set (E × ℝ × ℝ), IsCompact K → K ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ) →
      ∀ (v : E) (a c δ : ℝ), 0 < δ → ∃ F : E × ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧
        ∀ p ∈ K, |F p - u p.1 p.2.1| ≤ δ ∧
          -δ ≤ b p.1 v / 2 + Real.leviTest J F v a c p.1 p.2.1 p.2.2) :
    HasPositiveJointCurrent μ U R J b u := by
  refine ⟨hu, hb, ?_⟩
  intro φ hφ hc hs hp v a c
  let ν := μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ (Measure.prod volume volume)
  let L := fun p : E × ℝ × ℝ => Real.leviTest J φ v a c p.1 p.2.1 p.2.2
  let w := fun p : E × ℝ × ℝ => u p.1 p.2.1
  let B := fun p : E × ℝ × ℝ => φ p * b p.1 v / 2
  obtain ⟨hl, sl⟩ := Real.leviTest_regular J hφ v a c
  have cl : HasCompactSupport L := hc.of_isClosed_subset (isClosed_tsupport _) sl
  have iL : Integrable L ν := hl.integrable_of_hasCompactSupport cl
  have ip : Integrable φ ν := hφ.continuous.integrable_of_hasCompactSupport hc
  have ib : Integrable B ν :=
    ((hφ.continuous.mul ((hb v).comp continuous_fst)).integrable_of_hasCompactSupport
      hc.mul_right).div_const _
  have cw : Continuous w := hu.comp (continuous_fst.prodMk continuous_snd.fst)
  have iw : Integrable (fun p => w p * L p) ν :=
    (cw.mul hl).integrable_of_hasCompactSupport cl.mul_left
  have total : Integrable (fun p => B p + w p * L p) ν := ib.add iw
  have err : Integrable (fun p => φ p + |L p|) ν := ip.add iL.abs
  rw [reorder total]
  apply nonneg_error (B := ∫ p, φ p + |L p| ∂ν)
  intro δ hδ
  obtain ⟨F, hF, bound⟩ := approx (tsupport φ) hc hs v a c δ hδ
  let A := fun p : E × ℝ × ℝ => Real.leviTest J F v a c p.1 p.2.1 p.2.2
  have iF : Integrable (fun p => F p * L p) ν :=
    (hF.continuous.mul hl).integrable_of_hasCompactSupport cl.mul_left
  have iA : Integrable (fun p => φ p * A p) ν :=
    (hφ.continuous.mul (Real.leviTest_regular J hF v a c).1).integrable_of_hasCompactSupport
      hc.mul_right
  have pos : 0 ≤ ∫ p, B p + φ p * A p + δ * φ p ∂ν := by
    apply integral_nonneg
    intro p
    change 0 ≤ B p + φ p * A p + δ * φ p
    by_cases h : p ∈ tsupport φ
    · have hA : -δ ≤ b p.1 v / 2 + A p := (bound p h).2
      unfold B
      nlinarith [mul_le_mul_of_nonneg_left hA (hp p)]
    · have z : φ p = 0 := Classical.byContradiction fun hn => h (subset_tsupport φ hn)
      simp [B, z]
  have first : Integrable (fun p => B p + φ p * A p) ν := ib.add iA
  have absL : Integrable (fun p => |L p|) ν := iL.abs
  rw [integral_add first (ip.const_mul δ), integral_add ib iA] at pos
  unfold A at pos
  rw [← Real.integral_mul_leviTest J hF hφ hc v a c ν, integral_const_mul] at pos
  have comp : (∫ p, F p * L p ∂ν) ≤ (∫ p, w p * L p ∂ν) + δ * ∫ p, |L p| ∂ν := by
    rw [← integral_const_mul, ← integral_add iw (absL.const_mul _)]
    apply integral_mono iF (iw.add (absL.const_mul _))
    intro p
    change F p * L p ≤ w p * L p + δ * |L p|
    by_cases h : p ∈ tsupport φ
    · have hdiff : |F p - w p| ≤ δ := (bound p h).1
      have ineq := mul_le_mul_of_nonneg_right hdiff (abs_nonneg (L p))
      rw [← abs_mul] at ineq
      linarith [(le_abs_self _).trans ineq]
    · have z : L p = 0 := Classical.byContradiction fun hn => h (sl (subset_tsupport L hn))
      simp [z]
  rw [integral_add ib iw, integral_add ip absL]
  change 0 ≤ (∫ p, B p ∂ν) + (∫ p, F p * L p ∂ν) + δ * (∫ p, φ p ∂ν) at pos
  linarith

/-- A joint current paired against a single density on the product space.
This is useful for tests centered at an arbitrary point of the product. -/
theorem HasPositiveJointCurrent.pairing (h : HasPositiveJointCurrent μ U R J b u)
    {φ : E × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ)) (hp : ∀ p, 0 ≤ φ p)
    (v : E) (a c : ℝ) :
    0 ≤ ∫ p, φ p * b p.1 v / 2 + u p.1 p.2.1 * Real.leviTest J φ v a c p.1 p.2.1 p.2.2
      ∂μ.prod (volume.prod volume) := by
  let ν := μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have ib : Integrable (fun p : E × ℝ × ℝ => φ p * b p.1 v / 2) ν :=
    ((hφ.continuous.mul ((h.2.1 v).comp continuous_fst)).integrable_of_hasCompactSupport
      hc.mul_right).div_const _
  obtain ⟨hl, sl⟩ := Real.leviTest_regular J hφ v a c
  have iw : Integrable (fun p => u p.1 p.2.1 * Real.leviTest J φ v a c p.1 p.2.1 p.2.2) ν :=
    ((h.1.comp (continuous_fst.prodMk continuous_snd.fst)).mul hl).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hc.of_isClosed_subset (isClosed_tsupport _) sl))
  exact le_trans (h.2.2 φ hφ hc hs hp v a c) (reorder (ib.add iw)).le

end MeasureTheory
