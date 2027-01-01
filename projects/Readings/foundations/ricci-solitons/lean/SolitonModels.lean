/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Calculations for Ricci solitons

The book derives the geometric equations. In the radial equations m is
the sphere dimension and w is minus the outward potential derivative.
The damping argument below is adapted from Bennett Chow's project file
RicciFlow/Analysis/ODE/ScalarStability.lean for this standalone download.
-/
namespace RicciFlow.Geometry.SolitonModels

open Set Filter
open scoped Topology

/-- Compare the tangential Ricci equation with the derivative of the squared radius. -/
-- BEGIN READER moving_radius
theorem moving_radius {a y w : ℝ → ℝ} {s m l : ℝ} (ha : HasDerivAt a (y s) s)
    (hy : HasDerivAt y l s) (he : a s * l = (m - 1) * (1 - y s ^ 2) - w s * a s * y s) :
    HasDerivAt (fun t => a t * y t)
      ((m - 1) - (m - 2) * y s ^ 2 - w s * (a s * y s)) s := by
  apply (ha.mul hy).congr_deriv
  linarith
-- END READER moving_radius

/-- Remove the singular derivative of the tangential curvature at the pole.
The equations are multiplied by x before any substitution. -/
-- BEGIN READER tip_reduction
theorem tip_reduction {m c x k v h u p q : ℝ}
    (he : h = 1 - x * k) (hu : u = -k - x * p)
    (ht : u = (m - 1) * k - v - c)
    (hr : 2 * x * h * q = h * (-m * u - c - v) + x * v * u) :
    x * p + (m + 1) / 2 * k = (v - (m - 1) / 2 * k) + c ∧
    2 * h * (x * q - (m - 1) / 2 * (x * p)) = x * v * u ∧ h + x * k = 1 := by
  refine ⟨by linarith, ?_, by linarith⟩
  linear_combination hr - h * ((m - 1) * hu + ht)
-- END READER tip_reduction

/-- The two sectional curvatures satisfy a closed differential relation. -/
-- BEGIN READER radial_curvature
theorem radial_curvature {K L H w : ℝ → ℝ} {s m c d : ℝ}
    (hk : HasDerivAt K d s)
    (hl : HasDerivAt L (2 * H s * (K s - L s)) s)
    (hh : HasDerivAt H (-K s - H s ^ 2) s)
    (hw : HasDerivAt w (m * K s - c) s)
    (he : ∀ t, K t + (m - 1) * L t = c + w t * H t) :
    d = -(w s + (m - 1) * H s) * K s + (m - 1) * H s * L s := by
  have hd := (hk.add (hl.const_mul (m - 1))).unique
    (show HasDerivAt (fun t => K t + (m - 1) * L t) _ s from
      (funext he).symm ▸ (hw.mul hh).const_add c)
  linear_combination hd + H s * he s
-- END READER radial_curvature

/-- The scalar curvature and the potential derivative obey the steady conservation law. -/
-- BEGIN READER conserved_speed
theorem conserved_speed {K L w : ℝ → ℝ} {s m H : ℝ}
    (hw : HasDerivAt w (m * K s) s)
    (hk : HasDerivAt K (-(w s + (m - 1) * H) * K s + (m - 1) * H * L s) s)
    (hl : HasDerivAt L (2 * H * (K s - L s)) s)
    :
    HasDerivAt (fun t => 2 * m * K t + m * (m - 1) * L t + w t ^ 2) 0 s := by
  apply (((hk.const_mul (2 * m)).add (hl.const_mul (m * (m - 1)))).add
    (hw.pow 2)).congr_deriv
  dsimp
  ring
-- END READER conserved_speed

private theorem upper_exp_barrier {a b u : ℝ → ℝ} {T t α β M : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M) (hT : T ≤ t)
    (hu : ContinuousOn u (Icc T t)) (hinit : u T ≤ M)
    (hd : ∀ s ∈ Ico T t, HasDerivAt u (-a s * u s + b s) s)
    (ha : ∀ s ∈ Ico T t, α ≤ a s)
    (hb : ∀ s ∈ Ico T t, b s < α * β) :
    u t ≤ M * Real.exp (-α * (t - T)) + β := by
  let B : ℝ → ℝ := fun s => M * Real.exp (-α * (s - T)) + β
  have hB (s : ℝ) : HasDerivAt B (-α * (M * Real.exp (-α * (s - T)))) s := by
    have h := ((((hasDerivAt_id s).sub_const T).const_mul (-α)).exp.const_mul M).add_const β
    change HasDerivAt B (M * (Real.exp (-α * (s - T)) * (-α * 1))) s at h
    convert h using 1
    ring
  apply image_le_of_deriv_right_lt_deriv_boundary hu
    (fun s hs => (hd s hs).hasDerivWithinAt) (B := B)
    (by simpa [B] using hinit.trans (le_add_of_nonneg_right hβ.le))
    hB ?_ ⟨hT, le_rfl⟩
  intro s hs heq
  have hp : 0 ≤ M * Real.exp (-α * (s - T)) := mul_nonneg hM (Real.exp_pos _).le
  have hpos : 0 ≤ B s := by dsimp [B]; linarith
  have hcomp := mul_le_mul_of_nonneg_right (ha s hs) hpos
  rw [heq]
  dsimp [B] at hcomp ⊢
  linarith [hb s hs]

/-- Both signs of an actual forced solution have an exponentially decaying
initial term and the chosen strict forcing barrier. -/
private theorem abs_le_exp_add_of_forcing_lt {a b u : ℝ → ℝ} {T t α β : ℝ}
    (hβ : 0 < β) (hT : T ≤ t)
    (hu : ContinuousOn u (Icc T t))
    (hd : ∀ s ∈ Ico T t, HasDerivAt u (-a s * u s + b s) s)
    (ha : ∀ s ∈ Ico T t, α ≤ a s)
    (hb : ∀ s ∈ Ico T t, |b s| < α * β) :
    |u t| ≤ |u T| * Real.exp (-α * (t - T)) + β := by
  apply abs_le.mpr
  constructor
  · have hdneg (s : ℝ) (hs : s ∈ Ico T t) :
        HasDerivAt (fun z => -u z) (-a s * (-u s) + -b s) s := by
      convert (hd s hs).neg using 1
      ring
    have h := upper_exp_barrier hβ (abs_nonneg (u T)) hT hu.neg
      (neg_le_abs (u T)) hdneg ha (fun s hs => (neg_le_abs (b s)).trans_lt (hb s hs))
    change -u t ≤ _ at h
    linarith
  · exact upper_exp_barrier hβ (abs_nonneg (u T)) hT hu (le_abs_self (u T))
      hd ha (fun s hs => (le_abs_self (b s)).trans_lt (hb s hs))

/-- Uniform damping and a forcing tending to zero force both signs of the
actual solution to zero; no coefficient continuity is assumed. -/
private theorem tendsto_zero_of_uniform_damping {a b u : ℝ → ℝ} {T α : ℝ} (hα : 0 < α)
    (hd : ∀ s ∈ Ici T, HasDerivAt u (-a s * u s + b s) s)
    (ha : ∀ s ∈ Ici T, α ≤ a s)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hβ : 0 < ε / 2 := half_pos hε
  have hsmall : ∀ᶠ s in atTop, |b s| < α * (ε / 2) := by
    have h := hb.norm.eventually (gt_mem_nhds (by simpa using mul_pos hα hβ))
    simpa only [Real.norm_eq_abs] using h
  obtain ⟨S, hS⟩ := eventually_atTop.mp hsmall
  let U := max T S
  have hU : T ≤ U := le_max_left _ _
  have hexp : Tendsto (fun t : ℝ => |u U| * Real.exp (-α * (t - U))) atTop (𝓝 0) := by
    have htime : Tendsto (fun t : ℝ => t - U) atTop atTop := by
      simpa only [id_eq, sub_eq_add_neg] using
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_add
          (tendsto_const_nhds (x := -U))
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (htime.const_mul_atTop hα)
    simpa only [Function.comp_apply, neg_mul, mul_zero] using he.const_mul |u U|
  have htail : ∀ᶠ t in atTop, |u U| * Real.exp (-α * (t - U)) < ε / 2 :=
    hexp.eventually (gt_mem_nhds hβ)
  obtain ⟨V, hV⟩ := eventually_atTop.mp htail
  refine ⟨max U V, ?_⟩
  intro t ht
  have hUt : U ≤ t := (le_max_left U V).trans ht
  have hbound := abs_le_exp_add_of_forcing_lt hβ hUt
    (fun s hs => (hd s (hU.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hU.trans hs.1))
    (fun s hs => ha s (hU.trans hs.1))
    (fun s hs => hS s ((le_max_right T S).trans hs.1))
  rw [dist_zero_right, Real.norm_eq_abs]
  exact hbound.trans_lt (by linarith [hV t ((le_max_right U V).trans ht)])

/-- The product of radius and slope tends to the sphere dimension minus one. -/
-- BEGIN READER bryant_end
theorem bryant_end {a y w : ℝ → ℝ} {m T : ℝ}
    (ha : ∀ s ∈ Ici T, HasDerivAt a (y s) s)
    (he : ∀ s ∈ Ici T, ∃ l, HasDerivAt y l s ∧
      a s * l = (m - 1) * (1 - y s ^ 2) - w s * a s * y s)
    (hy : Tendsto y atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 1)) :
    Tendsto (fun s => a s * y s) atTop (𝓝 (m - 1)) := by
  let b := fun s => (1 - w s) * (m - 1) - (m - 2) * y s ^ 2
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul_const (m - 1)).sub
      ((hy.pow 2).const_mul (m - 2))
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (hw.eventually (lt_mem_nhds (show (1 : ℝ)/2 < 1 by norm_num)))
  let u := fun s => a s * y s - (m - 1)
  have hd (s : ℝ) (hs : s ∈ Ici (max S T)) : HasDerivAt u (-w s * u s + b s) s := by
    have ht : T ≤ s := (le_max_right _ _).trans hs
    obtain ⟨l,hl,h⟩ := he s ht
    apply ((moving_radius (ha s ht) hl h).sub_const (m - 1)).congr_deriv
    dsimp [u,b]
    ring
  have hu := tendsto_zero_of_uniform_damping (by norm_num : (0 : ℝ) < 1 / 2) hd
    (fun s hs => (hS s ((le_max_left _ _).trans hs)).le) hb
  simpa [u] using hu.add_const (m - 1)
-- END READER bryant_end

/-- A positive-curvature expander keeps at least a fixed fraction
of the Euclidean radial slope once the drift is controlled. -/
-- BEGIN READER expanding_slope
theorem expanding_slope {y a w s C : ℝ} (hs : 0 < s + C)
    (hy : 0 < y) (hw : 2 * w ≤ s + C) (hk : a ≤ 2 * w * y) :
    0 ≤ (s + C) * y - a ∧ a / (s + C) ≤ y := by
  have h := hk.trans (mul_le_mul_of_nonneg_right hw hy.le)
  exact ⟨sub_nonneg.mpr h, (div_le_iff₀ hs).mpr (by rwa [mul_comm])⟩
-- END READER expanding_slope

/-- Two simple poles in the surface equation cannot require the same period. -/
-- BEGIN READER pole_gap
theorem pole_gap {d : ℝ} (hd : 0 < d) :
    0 < Real.exp d * (d - 2) + d + 2 := by
  let g := fun t : ℝ => Real.exp t * (t - 1) + 1
  have hg : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold g; fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    have h := (((Real.hasDerivAt_exp x).mul ((hasDerivAt_id' x).sub_const 1)).add_const 1)
    unfold g
    erw [h.deriv]
    nlinarith [mul_pos (Real.exp_pos x) hx']
  let f := fun t : ℝ => Real.exp t * (t - 2) + t + 2
  have hf : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    have hh := hg (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hx'.le) hx'
    simp [g] at hh
    have i := hasDerivAt_id' x
    have h := ((((Real.hasDerivAt_exp x).mul (i.sub_const 2)).add i).add_const 2)
    unfold f
    erw [h.deriv]
    linarith
  have h := hf (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hd.le) hd
  norm_num [f] at h
  exact h
-- END READER pole_gap

/-- The logarithmic cutoff gives a constant independent of its outer radius. -/
-- BEGIN READER cutoff_bound
theorem cutoff_bound {n c h w e : ℝ} (hn : 0 < n) (hh : h ^ 2 ≤ 1)
    (hmin : 2 * w ≥ n * (2 * c * h ^ 2 - e)) :
    n * min c 0 - n * e / 2 ≤ w := by
  have hc : min c 0 ≤ c * h ^ 2 := by
    rcases le_total c 0 with hp | hp
    · rw [min_eq_left hp]
      nlinarith [mul_le_mul_of_nonpos_left hh hp]
    · rw [min_eq_right hp]
      exact mul_nonneg hp (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hc hn.le]
-- END READER cutoff_bound

/-- A square in the entropy derivative with a signed time parameter. -/
-- BEGIN READER entropy_square
theorem entropy_square {n τ trace norm : ℝ} (h : τ ≠ 0) :
    2 * τ * (norm - trace / τ + n / (4 * τ ^ 2)) =
      2 * τ * norm - 2 * trace + n / (2 * τ) := by
  field_simp
  ring
-- END READER entropy_square

/-- The diagonal derivation on the Heisenberg algebra and the three Ricci eigenvalues. -/
-- BEGIN READER nilsoliton
theorem nilsoliton {a b c l : ℝ} (hd : c = a + b)
    (hx : -(1 / 2) + a = l) (hy : -(1 / 2) + b = l) (hz : 1 / 2 + c = l) :
    a = -1 ∧ b = -1 ∧ c = -2 ∧ l = -(3 / 2) := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
-- END READER nilsoliton

end RicciFlow.Geometry.SolitonModels
