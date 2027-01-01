/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTerminalRay

/-! # The true terminal metric on all Euclidean perturbations of a marked pole -/
noncomputable section
open Set Filter DifferentialGeometry Topology
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

private theorem tendsto_intrinsic_of_tendsto_radial_dist (t : Iio (0 : ℝ))
    {ι : Type*} {l : Filter ι} (k : ι → ℝ) (hk : ∀ i, 0 < k i) (o : RoundCylinder)
    (x y : ι → RoundCylinder) (hx : Tendsto x l (𝓝 o)) (hy : Tendsto y l (𝓝 o)) {d : ℝ}
    (hd : Tendsto (fun i => dist (roundZoomMap t (k i) o (x i))
      (roundZoomMap t (k i) o (y i))) l (𝓝 d)) :
    Tendsto (fun i => k i * roundCylinderLength t (x i) (y i)) l (𝓝 d) := by
  let R := sliceRadius t
  have hR : 0 < R := sliceRadius_pos t
  let a := fun i => |(x i).2 - o.2| / R
  let b := fun i => |(y i).2 - o.2| / R
  let c := fun i => sphereAngle (x i).1 (y i).1 / 2
  have ha : Tendsto a l (𝓝 0) := by
    simpa only [a, sub_self, abs_zero, zero_div] using
      (hx.snd_nhds.sub_const o.2).abs.div_const R
  have hb : Tendsto b l (𝓝 0) := by
    simpa only [b, sub_self, abs_zero, zero_div] using
      (hy.snd_nhds.sub_const o.2).abs.div_const R
  have hc : Tendsto c l (𝓝 0) := by
    have h := (continuous_subtype_val.continuousAt.tendsto.comp hx.fst_nhds).inner
      (𝕜 := ℝ) (continuous_subtype_val.continuousAt.tendsto.comp hy.fst_nhds)
    simpa only [c, sphereAngle, Function.comp_apply, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, Real.arccos_one, zero_div] using
      (Real.continuous_arccos.continuousAt.tendsto.comp h).div_const 2
  let δ := fun i => a i + b i + c i
  have hδ : Tendsto δ l (𝓝 0) := by simpa only [δ, add_zero] using (ha.add hb).add hc
  have hsmall := hδ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hbounds := hsmall.mono fun i hi => by
    have ha₀ : 0 ≤ a i := div_nonneg (abs_nonneg _) hR.le
    have hb₀ : 0 ≤ b i := div_nonneg (abs_nonneg _) hR.le
    have hc₀ : 0 ≤ c i := div_nonneg (Real.arccos_nonneg _) (by norm_num)
    have hδ₀ : 0 ≤ δ i := add_nonneg (add_nonneg ha₀ hb₀) hc₀
    have hax : a i ≤ δ i := by dsimp only [δ]; linarith only [hb₀, hc₀]
    have hby : b i ≤ δ i := by dsimp only [δ]; linarith only [ha₀, hc₀]
    have hcθ : c i ≤ δ i := by dsimp only [δ]; linarith only [ha₀, hb₀]
    have h := roundZoomMap_dist_bounds t (hk i) hδ₀ hi.le o (x i) (y i)
      ((div_le_iff₀ hR).mp hax) ((div_le_iff₀ hR).mp hby)
      (by dsimp only [c] at hcθ; linarith only [hcθ])
    exact And.intro ((div_le_iff₀ (by linarith only [hδ₀] : 0 < 1 + δ i)).mpr
      (by simpa only [mul_comm (1 + δ i)] using h.2))
      ((le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hi))).mpr
      (by simpa only [mul_comm ((1 - δ i)^2)] using h.1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (hbounds.mono fun _ h => h.1)
    (hbounds.mono fun _ h => h.2)
  · simpa using! hd.div ((tendsto_const_nhds (x := (1 : ℝ))).add hδ) (by norm_num)
  · simpa using! hd.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).pow 2) (by norm_num)

private theorem terminalRay_continuousAt_zero (t : Iio (0 : ℝ)) (o : RoundCylinder)
    (w : Euc 4) : ContinuousAt (terminalRay t o w) 0 := by
  apply ContinuousAt.prodMk
  · exact tendsto_subtype_rng.mpr
      (linkTangentRay_hasDerivAt o.1 _ _).continuousAt
  · change ContinuousAt (fun h : ℝ => o.2 + h * _) 0
    fun_prop

/-- The rescaled genuine metric between any two of the calibrated moving poles
converges to their ordinary Euclidean distance. -/
theorem tendsto_terminalRay_pair_distance (t : Iio (0 : ℝ)) (o : RoundCylinder) (v w : Euc 4)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => (r i)⁻¹ * roundCylinderLength t (terminalRay t o v (r i))
      (terminalRay t o w (r i))) l (𝓝 (dist v w)) := by
  have hr' : Tendsto r l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr₀, Eventually.of_forall fun i => (hr i).ne'⟩
  have hp (u : Euc 4) : Tendsto (fun i => terminalRay t o u (r i)) l (𝓝 o) := by
    simpa only [terminalRay_zero] using! (terminalRay_continuousAt_zero t o u).tendsto.comp hr₀
  exact tendsto_intrinsic_of_tendsto_radial_dist t _ (fun i => inv_pos.mpr (hr i)) o _ _
    (hp v) (hp w) ((tendsto_roundZoomMap_terminalRay t o v hr').dist
      (tendsto_roundZoomMap_terminalRay t o w hr'))

end BryantBlueprint.SphericalEnd
