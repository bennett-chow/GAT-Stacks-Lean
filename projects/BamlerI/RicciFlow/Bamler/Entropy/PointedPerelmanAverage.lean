/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Signs

/-!
# Finite-scale control of actual pointed Perelman entropy

The same canonical density has nonincreasing W, and a finite scale
increment of scale times Nash entropy is controlled by the earlier W.
Thus small Nash entropy at any larger admitted scale controls W at a
smaller scale without differentiating a convergent sequence of Nash entropies.
The original doubled-scale interfaces remain projection corollaries.

Source: Bamler I, arXiv:2008.07093v3, proof of Theorem 10.2,
lines 2283--2284. This is an actual geometric input to the limit argument;
it does not construct compactness, kernel limits or vanishing dissipation.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
include hS hK hg hTb hflow hcarrier

/-- W of the actual pointed kernel is nonincreasing on every physical
positive scale, including the scale whose source is the earliest time. -/
theorem pointedWEntropy_antitoneOn_scale (x : M) :
    AntitoneOn (fun r => densityWEntropy (S.family.metric (T - r)) r
      (fun y => K x T y (T - r))) (Ioc 0 (T - a)) := by
  let W := fun r => densityWEntropy (S.family.metric (T - r)) r
    (fun y => K x T y (T - r))
  let J := Ioc 0 (T - a)
  have hd (r : ℝ) (hr : r ∈ J) :
      HasDerivWithinAt W (derivWithin W J r) J r := by
    have h := pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hr x
    exact h.congr_deriv (h.derivWithin (uniqueDiffOn_Ioc 0 (T - a) r hr)).symm
  have hnonpos (r : ℝ) (hr : r ∈ J) : derivWithin W J r ≤ 0 := by
    have h := pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hr x
    rw [h.derivWithin (uniqueDiffOn_Ioc 0 (T - a) r hr)]
    apply mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hr.1])
    exact integral_nonneg fun y => mul_nonneg
      (hK.positive (T - r) T (by linarith [hr.2]) (by linarith [hr.1]) hTb x y).le
      (normSq0S_nonneg _ y 2 _)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).mono interior_subset)
    (fun r hr => hnonpos r (interior_subset hr))

/-- The finite secant controls W with no supplied entropy derivative,
energy or dissipation estimate. Both positive scale endpoints are retained. -/
theorem scale_pointedNashEntropy_sub_le_gap_mul_pointedWEntropy
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L) (hL : L ≤ T - a) (x : M) :
    L * pointedNashEntropy S.family.metric K (T - L) T x -
      δ * pointedNashEntropy S.family.metric K (T - δ) T x ≤
        (L - δ) * densityWEntropy (S.family.metric (T - δ)) δ
          (fun y => K x T y (T - δ)) := by
  let N := fun r => pointedNashEntropy S.family.metric K (T - r) T x
  let W := fun r => densityWEntropy (S.family.metric (T - r)) r
    (fun y => K x T y (T - r))
  have hsub : Icc δ L ⊆ Ioc 0 (T - a) := fun _ hr =>
    ⟨hδ.trans_le hr.1, hr.2.trans hL⟩
  have hW : AntitoneOn W (Icc δ L) :=
    (pointedWEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier x).mono hsub
  have hd (r : ℝ) (hr : r ∈ Icc δ L) :
      HasDerivWithinAt (fun q => q * N q - W δ * q) (W r - W δ) (Icc δ L) r := by
    have h := ((scale_pointedNashEntropy_hasDerivWithinAt S hS hK hg hTb
      hflow hcarrier (hsub hr) x).mono hsub).sub
        ((hasDerivWithinAt_id r (Icc δ L)).const_mul (W δ))
    simpa only [id_eq, mul_one, Pi.sub_apply, N, W] using! h
  have hanti : AntitoneOn (fun r => r * N r - W δ * r) (Icc δ L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun r hr => (hd r hr).continuousWithinAt)
    · intro r hr
      exact (hd r (interior_subset hr)).mono interior_subset
    · intro r hr
      exact sub_nonpos.mpr (hW ⟨le_rfl, hδL.le⟩ (interior_subset hr)
        (interior_subset hr).1)
  have h := hanti ⟨le_rfl, hδL.le⟩ ⟨hδL.le, le_rfl⟩ hδL.le
  change L * N L - δ * N δ ≤ (L - δ) * W δ
  nlinarith only [h]

variable [NeZero (Module.finrank ℝ E)]

/-- A Nash entropy at any larger admitted scale quantitatively controls
actual W at the smaller scale. The coefficient is the exact finite-secant
ratio; the larger scale may equal the full physical age. -/
theorem abs_pointedWEntropy_le_neg_scale_ratio_mul_pointedNashEntropy
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L) (hL : L ≤ T - a) (x : M) :
    |densityWEntropy (S.family.metric (T - δ)) δ (fun y => K x T y (T - δ))| ≤
      -(L / (L - δ)) * pointedNashEntropy S.family.metric K (T - L) T x := by
  have hmem : δ ∈ Ioc 0 (T - a) := ⟨hδ, hδL.le.trans hL⟩
  have hinc := scale_pointedNashEntropy_sub_le_gap_mul_pointedWEntropy
    S hS hK hg hTb hflow hcarrier hδ hδL hL x
  have hN := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier hmem x
  have hW := pointedWEntropy_nonpos S hS hK hg hTb hflow hcarrier hmem x
  have hmul := mul_nonpos_of_nonneg_of_nonpos hδ.le hN
  have hlow : (L / (L - δ)) * pointedNashEntropy S.family.metric K (T - L) T x ≤
      densityWEntropy (S.family.metric (T - δ)) δ (fun y => K x T y (T - δ)) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sub_pos.mpr hδL)).2
    nlinarith only [hinc, hmul]
  rw [abs_of_nonpos hW]
  nlinarith only [hlow]

/-- A lower Nash bound at any larger admitted scale gives the actual
finite-secant W bound, with its precise scale ratio. -/
theorem abs_pointedWEntropy_le_of_nash_lower_bound_at_scale
    {δ L ε : ℝ} (hδ : 0 < δ) (hδL : δ < L) (hL : L ≤ T - a) (x : M)
    (hN : -ε ≤ pointedNashEntropy S.family.metric K (T - L) T x) :
    |densityWEntropy (S.family.metric (T - δ)) δ (fun y => K x T y (T - δ))| ≤
      (L / (L - δ)) * ε := by
  have h := abs_pointedWEntropy_le_neg_scale_ratio_mul_pointedNashEntropy
    S hS hK hg hTb hflow hcarrier hδ hδL hL x
  have hratio : 0 ≤ L / (L - δ) :=
    div_nonneg (hδ.trans hδL).le (sub_pos.mpr hδL).le
  have hm := mul_le_mul_of_nonneg_left hN hratio
  nlinarith only [h, hm]

/-- Nash entropy at twice the scale quantitatively controls actual W.
This uniform estimate, rather than differentiation of a limit, supplies
W convergence in the regularity argument. -/
theorem abs_pointedWEntropy_le_neg_two_mul_pointedNashEntropy
    {τ : ℝ} (hτ : 0 < τ) (h2τ : 2 * τ ≤ T - a) (x : M) :
    |densityWEntropy (S.family.metric (T - τ)) τ (fun y => K x T y (T - τ))| ≤
      -2 * pointedNashEntropy S.family.metric K (T - 2 * τ) T x := by
  have h := abs_pointedWEntropy_le_neg_scale_ratio_mul_pointedNashEntropy
    S hS hK hg hTb hflow hcarrier hτ (show τ < 2 * τ by linarith) h2τ x
  have hratio : (2 * τ) / (2 * τ - τ) = 2 := by
    rw [show 2 * τ - τ = τ by ring]
    exact mul_div_cancel_right₀ 2 hτ.ne'
  simpa only [hratio] using h

/-- A lower Nash bound at twice the scale produces the two-sided small W
bound with no W, derivative, energy or dissipation premise. -/
theorem abs_pointedWEntropy_le_of_nash_lower_bound
    {τ ε : ℝ} (hτ : 0 < τ) (h2τ : 2 * τ ≤ T - a) (x : M)
    (hN : -ε ≤ pointedNashEntropy S.family.metric K (T - 2 * τ) T x) :
    |densityWEntropy (S.family.metric (T - τ)) τ (fun y => K x T y (T - τ))| ≤ 2 * ε := by
  have h := abs_pointedWEntropy_le_neg_two_mul_pointedNashEntropy
    S hS hK hg hTb hflow hcarrier hτ h2τ x
  linarith only [h, hN]

end RicciFlow.Bamler.Entropy
