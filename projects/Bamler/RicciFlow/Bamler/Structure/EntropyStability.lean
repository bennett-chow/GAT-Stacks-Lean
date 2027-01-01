/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWComparison

/-!
# A small Nash drop controls W entropy

The forward analytic reduction in Bamler III
`Prop_NN_almost_constant_selfsimilar` follows directly from the exact secant
estimate. Keeping both Nash terms gives the explicit loss `L η / (L - τ)`;
this step needs neither a scalar lower bound nor an entropy lower bound.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- If Nash drops by at most `η` on `[σ,L]`, then W at `τ<L` is within
`L*η/(L-τ)` of Nash at any anchor scale in that band. -/
theorem abs_pointedWEntropy_sub_nash_le_of_nash_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T σ ρ τ L η : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hσ : 0 < σ) (hL : L ≤ T - a) (hρ : ρ ∈ Icc σ L) (hτ : τ ∈ Ico σ L)
    (hη : 0 ≤ η) (x : M)
    (hdrop : pointedNashEntropy S.family.metric K (T - σ) T x - η ≤
      pointedNashEntropy S.family.metric K (T - L) T x) :
    |densityWEntropy (S.family.metric (T - τ)) τ (fun y ↦ K x T y (T - τ)) -
      pointedNashEntropy S.family.metric K (T - ρ) T x| ≤ L * η / (L - τ) := by
  let N := fun v ↦ pointedNashEntropy S.family.metric K (T - v) T x
  let W := densityWEntropy (S.family.metric (T - τ)) τ (fun y ↦ K x T y (T - τ))
  have hτp : 0 < τ := hσ.trans_le hτ.1
  have hLp : 0 < L := hτp.trans hτ.2
  have hd : 0 < L - τ := sub_pos.mpr hτ.2
  have hm := pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier
    (Nat.pos_of_ne_zero (NeZero.ne _)) x
  have hsub : Icc σ L ⊆ Ioc 0 (T - a) := fun _ hv ↦ ⟨hσ.trans_le hv.1, hv.2.trans hL⟩
  have hσmem : σ ∈ Icc σ L := ⟨le_rfl, hρ.1.trans hρ.2⟩
  have hNτ : N τ ≤ N σ := hm (hsub hσmem) (hsub ⟨hτ.1, hτ.2.le⟩) hτ.1
  have hNρ : N ρ ≤ N σ := hm (hsub hσmem) (hsub hρ) hρ.1
  have hNL : N L ≤ N ρ := hm (hsub hρ) (hsub ⟨hσmem.2, le_rfl⟩) hρ.2
  have hWN : W ≤ N τ := pointedWEntropy_le_nashEntropy S hS hK hg hTb hflow hcarrier
    (hsub ⟨hτ.1, hτ.2.le⟩) x
  have hsec : L * N L - τ * N τ ≤ (L - τ) * W :=
    scale_pointedNashEntropy_sub_le_pointedWEntropy S hS hK hg hTb hflow hcarrier
      hτp hτ.2.le hL x
  change N σ - η ≤ N L at hdrop
  have hlower : N ρ - W ≤ L * η / (L - τ) := by
    apply (le_div_iff₀ hd).mpr
    have h1 := mul_le_mul_of_nonneg_left hdrop hLp.le
    have h2 := mul_le_mul_of_nonneg_left hNτ hτp.le
    have h3 := mul_le_mul_of_nonneg_left hNρ hd.le
    nlinarith only [hsec, h1, h2, h3]
  have hcoef : η ≤ L * η / (L - τ) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [mul_nonneg hη hτp.le]
  change |W - N ρ| ≤ L * η / (L - τ)
  apply abs_le.mpr
  constructor
  · linarith only [hlower]
  · linarith only [hWN, hNτ, hNL, hdrop, hcoef]

/-- On the source's inner scale band, a Nash drop of at most `δ` gives W
error at most `2δ` once `2δ ≤ ε`. The radius is arbitrary. -/
theorem abs_pointedWEntropy_sub_nash_le_two_mul_of_small_nash_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T δ ε r τ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδε : 2 * δ ≤ ε) (hr : 0 < r)
    (hL : δ⁻¹ * r ^ 2 ≤ T - a) (hτ : τ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) (x : M)
    (hdrop : pointedNashEntropy S.family.metric K (T - δ * r ^ 2) T x - δ ≤
      pointedNashEntropy S.family.metric K (T - δ⁻¹ * r ^ 2) T x) :
    |densityWEntropy (S.family.metric (T - τ)) τ (fun y ↦ K x T y (T - τ)) -
      pointedNashEntropy S.family.metric K (T - r ^ 2) T x| ≤ 2 * δ := by
  have hε : 0 < ε := (mul_pos (by norm_num : (0 : ℝ) < 2) hδ).trans_le hδε
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ₁
  have hρ : r ^ 2 ∈ Icc (δ * r ^ 2) (δ⁻¹ * r ^ 2) := by
    constructor
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ₁ hr2.le
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hδinv hr2.le
  have hσ : δ * r ^ 2 ≤ τ :=
    (mul_le_mul_of_nonneg_right (show δ ≤ ε by linarith only [hδ, hδε]) hr2.le).trans hτ.1
  have hτp : 0 < τ := (mul_pos hε hr2).trans_le hτ.1
  have hratio : 2 * ε⁻¹ ≤ δ⁻¹ := by
    have hh : (2 : ℝ) / ε ≤ 1 / δ := (div_le_div_iff₀ hε hδ).mpr (by linarith only [hδε])
    simpa only [div_eq_mul_inv, one_mul] using hh
  have htwice : 2 * τ ≤ δ⁻¹ * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hτ.2 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right hratio hr2.le
    nlinarith only [h1, h2]
  have hτL : τ < δ⁻¹ * r ^ 2 := by linarith only [htwice, hτp]
  have hh := abs_pointedWEntropy_sub_nash_le_of_nash_drop S hS hK hg hTb hflow hcarrier
    (mul_pos hδ hr2) hL hρ ⟨hσ, hτL⟩ hδ.le x hdrop
  apply hh.trans
  apply (div_le_iff₀ (sub_pos.mpr hτL)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left htwice hδ.le]

end RicciFlow.Bamler.Structure
