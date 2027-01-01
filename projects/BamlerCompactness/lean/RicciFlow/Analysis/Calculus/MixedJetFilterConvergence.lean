/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetLipschitz
import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pointwise convergence and uniform jet bounds give uniform convergence of all mixed jets

The "standard limit argument" behind `C^∞_loc` convergence: a family of smooth functions on a
closed cylinder `[α, β] × B̄(x₀, R)` with uniform bounds on every mixed jet `D_y^m ∂_t^k`, which
converges pointwise along a filter, converges uniformly on `[α, β] × B̄(x₀, r)`, `r < R`, in every
mixed jet. No compactness argument (Arzelà–Ascoli) is used: derivatives of the limit are
identified directly by difference quotients, using one more derivative bound.

All statements are for an arbitrary filter, so they apply to the natural topology of a metric
flow (which need not be first countable).

## Main results

- `tendstoUniformlyOn_of_tendsto_of_lipschitzOnWith`: equi-Lipschitz functions converging
  pointwise on a compact set converge uniformly on it.
- `tendsto_fderiv_of_tendsto_of_lipschitzOnWith`: on a finite-dimensional space, if `G_i → g`
  pointwise on an open convex set and the derivatives are equi-Lipschitz, the derivatives converge
  pointwise.
- `tendsto_derivWithin_of_tendsto_of_lipschitzOnWith`: the one-dimensional version with
  derivatives within a closed interval (one-sided at the endpoints).
- `tendstoUniformlyOn_mixedJet_of_tendsto`: uniform convergence of every mixed jet on the
  smaller cylinder.
-/

open Set Filter Topology Metric
open DifferentialGeometry.Analysis
open scoped ContDiff NNReal

noncomputable section

namespace RicciFlow.Analysis.Calculus

section Uniform

variable {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {l : Filter ι}

/-- **Equi-Lipschitz pointwise convergence is uniform on compact sets.** -/
theorem tendstoUniformlyOn_of_tendsto_of_lipschitzOnWith {K : Set X} (hK : IsCompact K)
    {G : ι → X → Y} {g : X → Y} {L : ℝ≥0} (hG : ∀ᶠ i in l, LipschitzOnWith L (G i) K)
    (hg : LipschitzOnWith L g K) (hlim : ∀ x ∈ K, Tendsto (fun i => G i x) l (𝓝 (g x))) :
    TendstoUniformlyOn G g l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ : ℝ := ε / (3 * (L + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact hK hδpos
  have hev : ∀ᶠ i in l, ∀ c ∈ t, dist (g c) (G i c) < ε / 3 :=
    (htfin.eventually_all).2 fun c hc =>
      (Metric.tendsto_nhds.1 (hlim c (htK hc)) (ε / 3) (by positivity)).mono
        fun i hi => by rwa [dist_comm]
  filter_upwards [hev, hG] with i hi hGi x hx
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (hcover hx)
  have hxc' : dist x c < δ := hxc
  have h1 : dist (g x) (g c) ≤ L * dist x c := hg.dist_le_mul x hx c (htK hct)
  have h2 : dist (G i c) (G i x) ≤ L * dist c x := hGi.dist_le_mul c (htK hct) x hx
  have hLδ : (L : ℝ) * δ < ε / 3 := by
    rw [hδ, mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [L.coe_nonneg]
  have hLd : (L : ℝ) * dist x c ≤ L * δ := mul_le_mul_of_nonneg_left hxc'.le L.coe_nonneg
  rw [dist_comm c x] at h2
  calc dist (g x) (G i x) ≤ dist (g x) (g c) + dist (g c) (G i c) + dist (G i c) (G i x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hi c hct]
    _ = ε := by ring


/-- **Joint continuity from equi-Lipschitz slices and pointwise convergence.** If the functions
`G x` are eventually (as `x → x₀`) `L`-Lipschitz on a neighbourhood `S` of `y₀` and
`G x y₀ → G x₀ y₀`, then `(x, y) ↦ G x y` is continuous at `(x₀, y₀)`. -/
theorem continuousAt_uncurry_of_lipschitzOnWith {X' Y' Z' : Type*} [TopologicalSpace X']
    [PseudoMetricSpace Y'] [PseudoMetricSpace Z'] {G : X' → Y' → Z'} {x₀ : X'} {y₀ : Y'}
    {S : Set Y'} (hS : S ∈ 𝓝 y₀) {L : ℝ≥0} (hL : ∀ᶠ x in 𝓝 x₀, LipschitzOnWith L (G x) S)
    (hlim : Tendsto (fun x => G x y₀) (𝓝 x₀) (𝓝 (G x₀ y₀))) :
    ContinuousAt (fun p : X' × Y' => G p.1 p.2) (x₀, y₀) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hy₀S : y₀ ∈ S := mem_of_mem_nhds hS
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
  set η := min δ (ε / (2 * (L + 1))) with hηdef
  have hη : 0 < η := lt_min hδ (by positivity)
  have h1 : ∀ᶠ p : X' × Y' in 𝓝 (x₀, y₀), p.2 ∈ ball y₀ η :=
    (continuous_snd.tendsto (x₀, y₀)).eventually (ball_mem_nhds y₀ hη)
  have h2 : ∀ᶠ p : X' × Y' in 𝓝 (x₀, y₀),
      LipschitzOnWith L (G p.1) S ∧ dist (G p.1 y₀) (G x₀ y₀) < ε / 2 :=
    (continuous_fst.tendsto (x₀, y₀)).eventually
      (hL.and (Metric.tendsto_nhds.1 hlim _ (half_pos hε)))
  filter_upwards [h1, h2] with p hp1 hp2
  have hpS : p.2 ∈ S := hδS (ball_subset_ball (min_le_left _ _) hp1)
  have hd : dist p.2 y₀ < η := hp1
  have hLη : (L : ℝ) * η ≤ ε / 2 := by
    have h3 : η ≤ ε / (2 * (L + 1)) := min_le_right _ _
    have h4 : (L : ℝ) * η ≤ (L + 1) * η := by nlinarith [hη.le]
    have h5 : ((L : ℝ) + 1) * η ≤ (L + 1) * (ε / (2 * (L + 1))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : ((L : ℝ) + 1) * (ε / (2 * (L + 1))) = ε / 2 := by field_simp
    linarith
  calc dist (G p.1 p.2) (G x₀ y₀) ≤ dist (G p.1 p.2) (G p.1 y₀) + dist (G p.1 y₀) (G x₀ y₀) :=
        dist_triangle _ _ _
    _ < L * η + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hp2.2
        calc dist (G p.1 p.2) (G p.1 y₀) ≤ L * dist p.2 y₀ := hp2.1.dist_le_mul _ hpS _ hy₀S
          _ ≤ L * η := mul_le_mul_of_nonneg_left hd.le L.coe_nonneg
    _ ≤ ε := by linarith

end Uniform

section Derivatives

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

/-- A first-order Taylor estimate along a segment from equi-Lipschitz derivatives: if `Φ` has
derivative `DΦ` on the segment `[z, w]` and `DΦ` is `C`-Lipschitz there, then
`‖Φ w - Φ z - DΦ z (w - z)‖ ≤ C ‖w - z‖²`. -/
theorem norm_sub_sub_fderiv_le_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → F} {DΦ : E → E →L[ℝ] F} {z w : E} {C : ℝ≥0}
    (hΦ : ∀ x ∈ segment ℝ z w, HasFDerivWithinAt Φ (DΦ x) (segment ℝ z w) x)
    (hL : LipschitzOnWith C DΦ (segment ℝ z w)) :
    ‖Φ w - Φ z - DΦ z (w - z)‖ ≤ C * ‖w - z‖ ^ 2 := by
  have hz : z ∈ segment ℝ z w := left_mem_segment ℝ z w
  have hbound : ∀ x ∈ segment ℝ z w, ‖DΦ x - DΦ z‖ ≤ C * ‖w - z‖ := by
    intro x hx
    have h1 := hL.dist_le_mul x hx z hz
    rw [dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have : a • z + b • w - z = b • (w - z) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg hb]
    calc b * ‖w - z‖ ≤ 1 * ‖w - z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖w - z‖ := one_mul _
  have h := (convex_segment z w).norm_image_sub_le_of_norm_hasFDerivWithin_le' hΦ hbound hz
    (right_mem_segment ℝ z w)
  calc ‖Φ w - Φ z - DΦ z (w - z)‖ ≤ C * ‖w - z‖ * ‖w - z‖ := h
    _ = C * ‖w - z‖ ^ 2 := by ring

/-- **Derivatives of pointwise limits from equi-Lipschitz derivatives.** On a finite-dimensional
space, if `G_i → g` pointwise on an open convex set `V`, all differentiable on `V` with
`C`-Lipschitz derivatives there, then `DG_i(z) → Dg(z)` for every `z ∈ V`. -/
theorem tendsto_fderiv_of_tendsto_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Set E} (hV : IsOpen V) (hVc : Convex ℝ V)
    {G : ι → E → F} {g : E → F} {C : ℝ≥0} (hG : ∀ᶠ i in l, DifferentiableOn ℝ (G i) V)
    (hg : DifferentiableOn ℝ g V) (hGL : ∀ᶠ i in l, LipschitzOnWith C (fderiv ℝ (G i)) V)
    (hgL : LipschitzOnWith C (fderiv ℝ g) V)
    (hlim : ∀ z ∈ V, Tendsto (fun i => G i z) l (𝓝 (g z))) {z : E} (hz : z ∈ V) :
    Tendsto (fun i => fderiv ℝ (G i) z) l (𝓝 (fderiv ℝ g z)) := by
  -- convergence in every direction
  have hdir : ∀ e : E, Tendsto (fun i => (fderiv ℝ (G i) z - fderiv ℝ g z) e) l (𝓝 0) := by
    intro e
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV z hz
    set h : ℝ := min (ρ / (2 * (‖e‖ + 1))) (ε / (8 * (C + 1) * (‖e‖ + 1) ^ 2)) with hhdef
    have hh : 0 < h := lt_min (by positivity) (by positivity)
    have hhρ : h * ‖e‖ < ρ := by
      have h1 : h ≤ ρ / (2 * (‖e‖ + 1)) := min_le_left _ _
      have h2 : ρ / (2 * (‖e‖ + 1)) * ‖e‖ < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg e]
      calc h * ‖e‖ ≤ ρ / (2 * (‖e‖ + 1)) * ‖e‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
        _ < ρ := h2
    set w : E := z + h • e with hw
    have hwz : w - z = h • e := by rw [hw]; abel
    have hwV : w ∈ V := hball (by
      rw [Metric.mem_ball, dist_eq_norm, hwz, norm_smul, Real.norm_of_nonneg hh.le]
      exact hhρ)
    have hsegV : segment ℝ z w ⊆ V := hVc.segment_subset hz hwV
    have hC : 2 * (C : ℝ) * h * ‖e‖ ^ 2 ≤ ε / 4 := by
      have h2 : h ≤ ε / (8 * (C + 1) * (‖e‖ + 1) ^ 2) := min_le_right _ _
      have he1 : ‖e‖ ^ 2 ≤ (‖e‖ + 1) ^ 2 := by nlinarith [norm_nonneg e]
      calc 2 * (C : ℝ) * h * ‖e‖ ^ 2 ≤ 2 * (C + 1) * h * (‖e‖ + 1) ^ 2 := by
            have : 0 ≤ h := hh.le
            gcongr
            · linarith
        _ ≤ 2 * (C + 1) * (ε / (8 * (C + 1) * (‖e‖ + 1) ^ 2)) * (‖e‖ + 1) ^ 2 := by
            gcongr
        _ = ε / 4 := by field_simp; ring
    have hlimw := hlim w hwV
    have hlimz := hlim z hz
    have hev : ∀ᶠ i in l, ‖G i w - g w‖ < h * ε / 4 ∧ ‖G i z - g z‖ < h * ε / 4 := by
      have hpos : 0 < h * ε / 4 := by positivity
      exact (tendsto_iff_norm_sub_tendsto_zero.1 hlimw |>.eventually (gt_mem_nhds hpos)).and
        (tendsto_iff_norm_sub_tendsto_zero.1 hlimz |>.eventually (gt_mem_nhds hpos))
    filter_upwards [hev, hG, hGL] with i hi hGi hGLi
    -- the Taylor estimate for `Φ = G i - g`
    set Φ : E → F := fun x => G i x - g x with hΦ
    have hD : ∀ x ∈ segment ℝ z w, HasFDerivWithinAt Φ (fderiv ℝ (G i) x - fderiv ℝ g x)
        (segment ℝ z w) x := by
      intro x hx
      have hxV := hsegV hx
      exact (((hGi x hxV).differentiableAt (hV.mem_nhds hxV)).hasFDerivAt.sub
        ((hg x hxV).differentiableAt (hV.mem_nhds hxV)).hasFDerivAt).hasFDerivWithinAt
    have hLip : LipschitzOnWith (C + C) (fun x => fderiv ℝ (G i) x - fderiv ℝ g x)
        (segment ℝ z w) := (hGLi.sub hgL).mono hsegV
    have htay := norm_sub_sub_fderiv_le_of_lipschitzOnWith hD hLip
    rw [hwz, norm_smul, Real.norm_of_nonneg hh.le] at htay
    have hlin : (fderiv ℝ (G i) z - fderiv ℝ g z) (h • e) =
        Φ w - Φ z - (Φ w - Φ z - (fderiv ℝ (G i) z - fderiv ℝ g z) (h • e)) :=
      (sub_sub_cancel _ _).symm
    have hsm : ‖(fderiv ℝ (G i) z - fderiv ℝ g z) (h • e)‖ =
        h * ‖(fderiv ℝ (G i) z - fderiv ℝ g z) e‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hh.le]
    have hnorm : h * ‖(fderiv ℝ (G i) z - fderiv ℝ g z) e‖ ≤
        h * ε / 4 + h * ε / 4 + (C + C) * (h * ‖e‖) ^ 2 := by
      rw [← hsm, hlin]
      calc ‖Φ w - Φ z - (Φ w - Φ z - (fderiv ℝ (G i) z - fderiv ℝ g z) (h • e))‖
          ≤ ‖Φ w‖ + ‖Φ z‖ + ‖Φ w - Φ z - (fderiv ℝ (G i) z - fderiv ℝ g z) (h • e)‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_sub_le _ _
        _ ≤ h * ε / 4 + h * ε / 4 + (C + C) * (h * ‖e‖) ^ 2 := by
            gcongr
            · exact hi.1.le
            · exact hi.2.le
            · simpa only [NNReal.coe_add] using htay
    rw [dist_zero_right]
    have hsq : (C + C : ℝ) * (h * ‖e‖) ^ 2 = h * (2 * C * h * ‖e‖ ^ 2) := by ring
    rw [hsq] at hnorm
    have hfin : h * ‖(fderiv ℝ (G i) z - fderiv ℝ g z) e‖ < h * ε := by
      calc h * ‖(fderiv ℝ (G i) z - fderiv ℝ g z) e‖
          ≤ h * ε / 4 + h * ε / 4 + h * (2 * C * h * ‖e‖ ^ 2) := hnorm
        _ ≤ h * ε / 4 + h * ε / 4 + h * (ε / 4) := by gcongr
        _ < h * ε := by nlinarith
    exact lt_of_mul_lt_mul_left hfin hh.le
  -- convergence of the operators, through a basis
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let b := Module.finBasis ℝ E
  set Cb : ℝ := (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) *
    ‖b.equivFunL.toContinuousLinearMap‖ with hCb
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (Cb + 1)) := div_pos hε (by linarith)
  have hev : ∀ᶠ i in l, ∀ j, ‖(fderiv ℝ (G i) z - fderiv ℝ g z) (b j)‖ ≤ ε / (2 * (Cb + 1)) :=
    eventually_all.2 fun j => (Metric.tendsto_nhds.1 (hdir (b j)) (ε / (2 * (Cb + 1))) hε').mono
      fun i hi => by rw [dist_zero_right] at hi; exact hi.le
  filter_upwards [hev] with i hi
  rw [dist_zero_right, norm_norm]
  have hop := b.opNorm_le (u := fderiv ℝ (G i) z - fderiv ℝ g z) hε'.le hi
  calc ‖fderiv ℝ (G i) z - fderiv ℝ g z‖ ≤ Fintype.card (Fin (Module.finrank ℝ E)) •
        ‖b.equivFunL.toContinuousLinearMap‖ * (ε / (2 * (Cb + 1))) := hop
    _ = Cb * (ε / (2 * (Cb + 1))) := by rw [nsmul_eq_mul, hCb]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- A first-order Taylor estimate on a real segment from a Lipschitz derivative within it. -/
theorem norm_sub_sub_deriv_le_of_lipschitzOnWith {Φ : ℝ → F} {DΦ : ℝ → F} {s w : ℝ} {C : ℝ≥0}
    (hΦ : ∀ x ∈ segment ℝ s w, HasDerivWithinAt Φ (DΦ x) (segment ℝ s w) x)
    (hL : LipschitzOnWith C DΦ (segment ℝ s w)) :
    ‖Φ w - Φ s - (w - s) • DΦ s‖ ≤ C * |w - s| ^ 2 := by
  have hs : s ∈ segment ℝ s w := left_mem_segment ℝ s w
  have hw : w ∈ segment ℝ s w := right_mem_segment ℝ s w
  have hbound : ∀ x ∈ segment ℝ s w, ‖DΦ x - DΦ s‖ ≤ C * |w - s| := by
    intro x hx
    have h1 := hL.dist_le_mul x hx s hs
    rw [dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have : a • s + b • w - s = b * (w - s) := by
      rw [show a = 1 - b by linarith, smul_eq_mul, smul_eq_mul]
      ring
    rw [Real.dist_eq, this, abs_mul, abs_of_nonneg hb]
    calc b * |w - s| ≤ 1 * |w - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |w - s| := one_mul _
  have hψ : ∀ x ∈ segment ℝ s w, HasDerivWithinAt (fun y => Φ y - (y - s) • DΦ s)
      (DΦ x - DΦ s) (segment ℝ s w) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y : ℝ => (y - s) • DΦ s) ((1 : ℝ) • DΦ s)
        (segment ℝ s w) x := ((hasDerivWithinAt_id x _).sub_const s).smul_const (DΦ s)
    rw [one_smul] at h1
    exact (hΦ x hx).sub h1
  have h := (convex_segment s w).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbound hs hw
  rw [Real.norm_eq_abs] at h
  calc ‖Φ w - Φ s - (w - s) • DΦ s‖ = ‖Φ w - (w - s) • DΦ s - (Φ s - (s - s) • DΦ s)‖ := by
        rw [sub_self, zero_smul, sub_zero]
        abel_nf
    _ ≤ C * |w - s| * |w - s| := h
    _ = C * |w - s| ^ 2 := by ring

/-- **One-dimensional derivatives of pointwise limits, within a closed interval.** If `G_i → g`
pointwise on `[α, β]`, `α < β`, all differentiable within `[α, β]` with `C`-Lipschitz derivatives
within `[α, β]`, then the derivatives within `[α, β]` converge at every point of `[α, β]`. -/
theorem tendsto_derivWithin_of_tendsto_of_lipschitzOnWith {α β : ℝ} (hαβ : α < β)
    {G : ι → ℝ → F} {g : ℝ → F} {C : ℝ≥0}
    (hG : ∀ᶠ i in l, DifferentiableOn ℝ (G i) (Icc α β)) (hg : DifferentiableOn ℝ g (Icc α β))
    (hGL : ∀ᶠ i in l, LipschitzOnWith C (derivWithin (G i) (Icc α β)) (Icc α β))
    (hgL : LipschitzOnWith C (derivWithin g (Icc α β)) (Icc α β))
    (hlim : ∀ t ∈ Icc α β, Tendsto (fun i => G i t) l (𝓝 (g t))) {t : ℝ} (ht : t ∈ Icc α β) :
    Tendsto (fun i => derivWithin (G i) (Icc α β) t) l (𝓝 (derivWithin g (Icc α β) t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  -- a step `w` inside `[α, β]` on the side with room
  set h : ℝ := min ((β - α) / 2) (ε / (8 * (C + 1))) with hhdef
  have hh : 0 < h := lt_min (by linarith) (by positivity)
  have hhβα : h ≤ (β - α) / 2 := min_le_left _ _
  obtain ⟨w, hwI, hwt⟩ : ∃ w ∈ Icc α β, |w - t| = h := by
    by_cases hmid : t ≤ (α + β) / 2
    · exact ⟨t + h, ⟨by linarith [ht.1], by linarith⟩, by
        rw [show t + h - t = h by ring, abs_of_pos hh]⟩
    · push Not at hmid
      exact ⟨t - h, ⟨by linarith, by linarith [ht.2]⟩, by
        rw [show t - h - t = -h by ring, abs_neg, abs_of_pos hh]⟩
  have hsegI : segment ℝ t w ⊆ Icc α β := (convex_Icc α β).segment_subset ht hwI
  have hC : 2 * (C : ℝ) * h ≤ ε / 4 := by
    have h2 : h ≤ ε / (8 * (C + 1)) := min_le_right _ _
    calc 2 * (C : ℝ) * h ≤ 2 * (C + 1) * h := by gcongr; linarith
      _ ≤ 2 * (C + 1) * (ε / (8 * (C + 1))) := by gcongr
      _ = ε / 4 := by field_simp; ring
  have hev : ∀ᶠ i in l, ‖G i w - g w‖ < h * ε / 4 ∧ ‖G i t - g t‖ < h * ε / 4 := by
    have hpos : 0 < h * ε / 4 := by positivity
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (hlim w hwI) |>.eventually (gt_mem_nhds hpos)).and
      (tendsto_iff_norm_sub_tendsto_zero.1 (hlim t ht) |>.eventually (gt_mem_nhds hpos))
  filter_upwards [hev, hG, hGL] with i hi hGi hGLi
  set Φ : ℝ → F := fun x => G i x - g x with hΦ
  set DΦ : ℝ → F := fun x => derivWithin (G i) (Icc α β) x - derivWithin g (Icc α β) x
    with hDΦ
  have hD : ∀ x ∈ segment ℝ t w, HasDerivWithinAt Φ (DΦ x) (segment ℝ t w) x := by
    intro x hx
    have hxI := hsegI hx
    exact (((hGi x hxI).hasDerivWithinAt).sub (hg x hxI).hasDerivWithinAt).mono hsegI
  have hLip : LipschitzOnWith (C + C) DΦ (segment ℝ t w) := (hGLi.sub hgL).mono hsegI
  have htay := norm_sub_sub_deriv_le_of_lipschitzOnWith hD hLip
  rw [hwt] at htay
  have hlin : (w - t) • DΦ t = Φ w - Φ t - (Φ w - Φ t - (w - t) • DΦ t) := by abel
  have hsm : ‖(w - t) • DΦ t‖ = h * ‖DΦ t‖ := by rw [norm_smul, Real.norm_eq_abs, hwt]
  have hnorm : h * ‖DΦ t‖ ≤ h * ε / 4 + h * ε / 4 + (C + C) * h ^ 2 := by
    rw [← hsm, hlin]
    calc ‖Φ w - Φ t - (Φ w - Φ t - (w - t) • DΦ t)‖
        ≤ ‖Φ w‖ + ‖Φ t‖ + ‖Φ w - Φ t - (w - t) • DΦ t‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ h * ε / 4 + h * ε / 4 + (C + C) * h ^ 2 := by
          gcongr
          · exact hi.1.le
          · exact hi.2.le
          · simpa only [NNReal.coe_add] using htay
  rw [dist_zero_right, norm_norm]
  have hfin : h * ‖DΦ t‖ < h * ε := by
    calc h * ‖DΦ t‖ ≤ h * ε / 4 + h * ε / 4 + h * (2 * C * h) := by
          have : (C + C : ℝ) * h ^ 2 = h * (2 * C * h) := by ring
          linarith
      _ ≤ h * ε / 4 + h * ε / 4 + h * (ε / 4) := by gcongr
      _ < h * ε := by nlinarith
  exact lt_of_mul_lt_mul_left hfin hh.le

end Derivatives

section MixedJets

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

/-- **The mixed jet** `D_y^m ∂_t^k u(t, y)`: the `m`-th spatial derivative of the `k`-th time
derivative within `[α, β]`. -/
def mixedJet (α β : ℝ) (k m : ℕ) (u : ℝ → E → F) (t : ℝ) (y : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F :=
  iteratedFDeriv ℝ m (fun z => iteratedDerivWithin k (fun s => u s z) (Icc α β) t) y

/-- The mixed jet of order `(0, 0)` is the value. -/
theorem mixedJet_zero_zero (α β : ℝ) (u : ℝ → E → F) (t : ℝ) (y : E) :
    mixedJet α β 0 0 u t y = (continuousMultilinearCurryFin0 ℝ E F).symm (u t y) := by
  simp only [mixedJet, iteratedDerivWithin_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply]

/-- Mixed jets of a smooth function on `[α, β] × U` are jointly smooth there. -/
theorem contDiffOn_mixedJet {α β : ℝ} (hαβ : α < β) {U : Set E} (hU : IsOpen U)
    {u : ℝ → E → F} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc α β ×ˢ U)) (k m : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => mixedJet α β k m u p.1 p.2) (Icc α β ×ˢ U) :=
  spatial_iteratedFDeriv_contDiffOn
    (G := fun t z => iteratedDerivWithin k (fun s => u s z) (Icc α β) t) hU
    (time_iteratedDerivWithin_contDiffOn (uniqueDiffOn_Icc hαβ) hU hu k) m

/-- `[α, β]` lies in the closure of its interior when `α < β`. -/
theorem Icc_subset_closure_interior {α β : ℝ} (hαβ : α < β) :
    Icc α β ⊆ closure (interior (Icc α β)) := by
  rw [interior_Icc, closure_Ioo hαβ.ne]

/-- **Joint Lipschitz bound for a mixed jet** on `[α, β] × V`, `V` convex in the open `U`, from
bounds on the next time and space jets. -/
theorem lipschitzOnWith_mixedJet {α β : ℝ} (hαβ : α < β) {U V : Set E} (hU : IsOpen U)
    (hV : Convex ℝ V) (hVU : V ⊆ U) {u : ℝ → E → F}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc α β ×ˢ U)) (k m : ℕ) {T X : ℝ≥0}
    (hT : ∀ t ∈ Icc α β, ∀ y ∈ V, ‖mixedJet α β (k + 1) m u t y‖ ≤ T)
    (hX : ∀ t ∈ Icc α β, ∀ y ∈ V, ‖mixedJet α β k (m + 1) u t y‖ ≤ X) :
    LipschitzOnWith (T + X) (fun p : ℝ × E => mixedJet α β k m u p.1 p.2) (Icc α β ×ˢ V) :=
  lipschitzOnWith_mixed_jet (uniqueDiffOn_Icc hαβ) (Icc_subset_closure_interior hαβ)
    (convex_Icc α β) hU hV hVU hu k m T X hT hX

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The Lipschitz property on a set depends only on the values on that set. -/
theorem lipschitzOnWith_congr {X : Type*} [PseudoMetricSpace X] {s : Set X} {G G' : X → F}
    {L : ℝ≥0} (hG : LipschitzOnWith L G s) (h : EqOn G G' s) : LipschitzOnWith L G' s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [← h hx, ← h hy]
    exact hG.dist_le_mul x hx y hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A function Lipschitz on a product restricts to a Lipschitz function of the time variable. -/
theorem lipschitzOnWith_time_slice {A : Set ℝ} {V : Set E} {G : ℝ × E → F} {L : ℝ≥0}
    (hG : LipschitzOnWith L G (A ×ˢ V)) {y : E} (hy : y ∈ V) :
    LipschitzOnWith L (fun s => G (s, y)) A := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
  have h := hG.dist_le_mul (s, y) ⟨hs, hy⟩ (s', y) ⟨hs', hy⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using h

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A function Lipschitz on a product restricts to a Lipschitz function of the space variable. -/
theorem lipschitzOnWith_space_slice {A : Set ℝ} {V : Set E} {G : ℝ × E → F} {L : ℝ≥0}
    (hG : LipschitzOnWith L G (A ×ˢ V)) {t : ℝ} (ht : t ∈ A) :
    LipschitzOnWith L (fun z => G (t, z)) V := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have h := hG.dist_le_mul (t, z) ⟨ht, hz⟩ (t, z') ⟨ht, hz'⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h

/-- **Uniform convergence of every mixed jet from pointwise convergence and uniform jet bounds.**
Let `f_i`, `g` be `C^∞` on `[α, β] × U`, `U` open in a finite-dimensional space, with
`B̄(x₀, R) ⊆ U`. If every mixed jet `D_y^m ∂_t^k` is bounded on `[α, β] × B̄(x₀, R)` by one
constant for `g` and eventually for all `f_i`, and `f_i → g` pointwise on `[α, β] × B̄(x₀, R)`,
then every mixed jet of `f_i` converges uniformly on `[α, β] × B̄(x₀, r)`, `r < R`, to that of
`g`. -/
theorem tendstoUniformlyOn_mixedJet_of_tendsto [FiniteDimensional ℝ E] {α β : ℝ} (hαβ : α < β)
    {U : Set E} (hU : IsOpen U) {x₀ : E} {r R : ℝ} (hrR : r < R) (hRU : closedBall x₀ R ⊆ U)
    {f : ι → ℝ → E → F} {g : ℝ → E → F}
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (Icc α β ×ˢ U))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc α β ×ˢ U))
    (hb : ∀ k m, ∃ B : ℝ≥0, (∀ᶠ i in l, ∀ t ∈ Icc α β, ∀ y ∈ closedBall x₀ R,
        ‖mixedJet α β k m (f i) t y‖ ≤ B) ∧
      ∀ t ∈ Icc α β, ∀ y ∈ closedBall x₀ R, ‖mixedJet α β k m g t y‖ ≤ B)
    (hlim : ∀ t ∈ Icc α β, ∀ y ∈ closedBall x₀ R, Tendsto (fun i => f i t y) l (𝓝 (g t y)))
    (k m : ℕ) :
    TendstoUniformlyOn (fun i (p : ℝ × E) => mixedJet α β k m (f i) p.1 p.2)
      (fun p => mixedJet α β k m g p.1 p.2) l (Icc α β ×ˢ closedBall x₀ r) := by
  set J := Icc α β with hJdef
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hαβ
  have hacc := Icc_subset_closure_interior hαβ
  set V := ball x₀ R with hVdef
  have hVU : V ⊆ U := ball_subset_closedBall.trans hRU
  choose B hBf hBg using hb
  -- joint Lipschitz bounds for every mixed jet, on the closed cylinder
  have hLf : ∀ k m, ∀ᶠ i in l, LipschitzOnWith (B (k + 1) m + B k (m + 1))
      (fun p : ℝ × E => mixedJet α β k m (f i) p.1 p.2) (J ×ˢ closedBall x₀ R) := by
    intro k m
    filter_upwards [hf, hBf (k + 1) m, hBf k (m + 1)] with i hi h1 h2
    exact lipschitzOnWith_mixedJet hαβ hU (convex_closedBall x₀ R) hRU hi k m h1 h2
  have hLg : ∀ k m, LipschitzOnWith (B (k + 1) m + B k (m + 1))
      (fun p : ℝ × E => mixedJet α β k m g p.1 p.2) (J ×ˢ closedBall x₀ R) := fun k m =>
    lipschitzOnWith_mixedJet hαβ hU (convex_closedBall x₀ R) hRU hg k m (hBg (k + 1) m)
      (hBg k (m + 1))
  -- smoothness of the time slices and space slices of mixed jets
  have htimeDiff : ∀ {u : ℝ → E → F}, ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U) →
      ∀ k m, ∀ y ∈ U, DifferentiableOn ℝ (fun s => mixedJet α β k m u s y) J := by
    intro u hu k m y hy
    exact ((contDiffOn_mixedJet hαβ hU hu k m).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hy⟩)).differentiableOn (by simp)
  have hspaceDiff : ∀ {u : ℝ → E → F}, ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U) →
      ∀ k m, ∀ t ∈ J, DifferentiableOn ℝ (fun z => mixedJet α β k m u t z) U := by
    intro u hu k m t ht
    exact ((contDiffOn_mixedJet hαβ hU hu k m).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht, hz⟩)).differentiableOn (by simp)
  -- time derivatives of mixed jets raise the time order
  have hderivT : ∀ {u : ℝ → E → F}, ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U) →
      ∀ k m, ∀ y ∈ U, ∀ s ∈ J,
        derivWithin (fun s => mixedJet α β k m u s y) J s = mixedJet α β (k + 1) m u s y := by
    intro u hu k m y hy s hs
    exact derivWithin_mixed_jet hJ hacc hU hu k m hs hy
  -- space derivatives of mixed jets raise the space order
  set e : ∀ m : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F ≃ₗᵢ[ℝ]
      (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) :=
    fun m => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F) with he
  have hderivX : ∀ (u : ℝ → E → F) k m t z,
      fderiv ℝ (fun z => mixedJet α β k m u t z) z = e m (mixedJet α β k (m + 1) u t z) := by
    intro u k m t z
    simp only [mixedJet, he, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  -- pointwise convergence of every mixed jet on `J × V`
  have hP0 : ∀ t ∈ J, ∀ y ∈ closedBall x₀ R,
      Tendsto (fun i => mixedJet α β 0 0 (f i) t y) l (𝓝 (mixedJet α β 0 0 g t y)) := by
    intro t ht y hy
    simp only [mixedJet_zero_zero]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp
      (hlim t ht y hy)
  have hPk : ∀ k, ∀ t ∈ J, ∀ y ∈ closedBall x₀ R,
      Tendsto (fun i => mixedJet α β k 0 (f i) t y) l (𝓝 (mixedJet α β k 0 g t y)) := by
    intro k
    induction k with
    | zero => exact hP0
    | succ k ih =>
      intro t ht y hy
      have hyU := hRU hy
      have hGL : ∀ᶠ i in l, LipschitzOnWith (B (k + 2) 0 + B (k + 1) 1)
          (derivWithin (fun s => mixedJet α β k 0 (f i) s y) J) J := by
        filter_upwards [hf, hLf (k + 1) 0] with i hi hLi
        exact lipschitzOnWith_congr (lipschitzOnWith_time_slice hLi hy)
          fun s hs => (hderivT hi k 0 y hyU s hs).symm
      have hgL : LipschitzOnWith (B (k + 2) 0 + B (k + 1) 1)
          (derivWithin (fun s => mixedJet α β k 0 g s y) J) J :=
        lipschitzOnWith_congr (lipschitzOnWith_time_slice (hLg (k + 1) 0) hy)
          fun s hs => (hderivT hg k 0 y hyU s hs).symm
      have h := tendsto_derivWithin_of_tendsto_of_lipschitzOnWith hαβ
        (hf.mono fun i hi => htimeDiff hi k 0 y hyU) (htimeDiff hg k 0 y hyU) hGL hgL
        (fun s hs => ih s hs y hy) ht
      rw [hderivT hg k 0 y hyU t ht] at h
      refine h.congr' ?_
      filter_upwards [hf] with i hi
      exact hderivT hi k 0 y hyU t ht
  have hPkm : ∀ k m, ∀ t ∈ J, ∀ y ∈ V,
      Tendsto (fun i => mixedJet α β k m (f i) t y) l (𝓝 (mixedJet α β k m g t y)) := by
    intro k m
    induction m with
    | zero => exact fun t ht y hy => hPk k t ht y (ball_subset_closedBall hy)
    | succ m ih =>
      intro t ht y hy
      have hGL : ∀ᶠ i in l, LipschitzOnWith (1 * (B (k + 1) (m + 1) + B k (m + 2)))
          (fderiv ℝ (fun z => mixedJet α β k m (f i) t z)) V := by
        filter_upwards [hLf k (m + 1)] with i hLi
        have hfun : fderiv ℝ (fun z => mixedJet α β k m (f i) t z) =
            (e m) ∘ fun z => mixedJet α β k (m + 1) (f i) t z :=
          funext fun z => hderivX (f i) k m t z
        rw [hfun]
        exact (e m).lipschitzWith.comp_lipschitzOnWith
          ((lipschitzOnWith_space_slice hLi ht).mono ball_subset_closedBall)
      have hgL : LipschitzOnWith (1 * (B (k + 1) (m + 1) + B k (m + 2)))
          (fderiv ℝ (fun z => mixedJet α β k m g t z)) V := by
        have hfun : fderiv ℝ (fun z => mixedJet α β k m g t z) =
            (e m) ∘ fun z => mixedJet α β k (m + 1) g t z :=
          funext fun z => hderivX g k m t z
        rw [hfun]
        exact (e m).lipschitzWith.comp_lipschitzOnWith
          ((lipschitzOnWith_space_slice (hLg k (m + 1)) ht).mono ball_subset_closedBall)
      have h := tendsto_fderiv_of_tendsto_of_lipschitzOnWith isOpen_ball (convex_ball x₀ R)
        (hf.mono fun i hi => (hspaceDiff hi k m t ht).mono hVU)
        ((hspaceDiff hg k m t ht).mono hVU) hGL hgL (fun z hz => ih t ht z hz) hy
      rw [hderivX g k m t y] at h
      have h' := ((e m).symm.continuous.tendsto _).comp h
      simp only [LinearIsometryEquiv.symm_apply_apply] at h'
      refine h'.congr fun i => ?_
      simp only [Function.comp_apply, hderivX (f i) k m t y,
        LinearIsometryEquiv.symm_apply_apply]
  -- equi-Lipschitz pointwise convergence on the compact smaller cylinder
  refine tendstoUniformlyOn_of_tendsto_of_lipschitzOnWith
    (isCompact_Icc.prod (isCompact_closedBall x₀ r))
    ((hLf k m).mono fun i hi => hi.mono (prod_mono subset_rfl
      (closedBall_subset_closedBall hrR.le)))
    ((hLg k m).mono (prod_mono subset_rfl (closedBall_subset_closedBall hrR.le))) ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact hPkm k m t ht y (closedBall_subset_ball hrR hy)

end MixedJets

end RicciFlow.Analysis.Calculus

end
