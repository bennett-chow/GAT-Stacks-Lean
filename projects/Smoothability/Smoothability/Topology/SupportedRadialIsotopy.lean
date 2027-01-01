/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-! # Supported radial changes of the original norm

The map fixes the ball of radius `a` and every point of norm at least `d`,
and moves radius `b` to radius `c`, linearly on the two intervening radial
intervals. A formula using actual radial retractions makes joint continuity
valid also at `a = 0`. The inverse is constructed by swapping `b` and `c`.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), p.191, the definition of the radial maps preceding
the useful lemma. Consulted primary scan:
`work/ks-references/Kister1964Microbundles.pdf`, from
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This is the radial ingredient only, not the subsequent parametric engulfing
or the global microbundle theorem.
-/

public section
noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Smoothability.SupportedRadial

/-- The actual scalar radius function, written without discontinuous branches. -/
@[expose] def radius (a b c d s : ℝ) : ℝ :=
  s + (c - b) / (b - a) * (min s b - min s a) -
    (c - b) / (d - b) * (min s d - min s b)

theorem radius_of_le (a b c d s : ℝ) (hab : a < b) (hbd : b < d) (hs : s ≤ a) :
    radius a b c d s = s := by
  simp [radius, min_eq_left hs, min_eq_left (hs.trans hab.le),
    min_eq_left (hs.trans (hab.trans hbd).le)]

theorem radius_of_ge (a b c d s : ℝ) (hab : a < b) (hbd : b < d) (hs : d ≤ s) :
    radius a b c d s = s := by
  simp only [radius, min_eq_right hs, min_eq_right (hbd.le.trans hs),
    min_eq_right ((hab.trans hbd).le.trans hs)]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'),
    div_mul_cancel₀ _ (sub_ne_zero.mpr hbd.ne')]
  ring

theorem radius_of_mem_left (a b c d s : ℝ) (hab : a < b) (hbd : b < d)
    (has : a ≤ s) (hsb : s ≤ b) :
    radius a b c d s = a + (s - a) / (b - a) * (c - a) := by
  simp only [radius, min_eq_left hsb, min_eq_right has,
    min_eq_left (hsb.trans hbd.le), sub_self, mul_zero, sub_zero]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem radius_of_mem_right (a b c d s : ℝ) (hab : a < b) (hbd : b < d)
    (hbs : b ≤ s) (hsd : s ≤ d) :
    radius a b c d s = c + (s - b) / (d - b) * (d - c) := by
  simp only [radius, min_eq_right hbs, min_eq_right (hab.le.trans hbs),
    min_eq_left hsd]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  field_simp [sub_ne_zero.mpr hbd.ne']
  ring

theorem radius_mem_left (a b c d s : ℝ) (hab : a < b) (hbd : b < d)
    (hac : a < c) (has : a ≤ s) (hsb : s ≤ b) :
    radius a b c d s ∈ Icc a c := by
  rw [radius_of_mem_left a b c d s hab hbd has hsb]
  have hq0 : 0 ≤ (s - a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr has) (sub_pos.mpr hab).le
  have hq1 : (s - a) / (b - a) ≤ 1 :=
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hsb a)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hq0 (sub_pos.mpr hac).le)
  · have hh := mul_le_mul_of_nonneg_right hq1 (sub_pos.mpr hac).le
    linarith

theorem radius_mem_right (a b c d s : ℝ) (hab : a < b) (hbd : b < d)
    (hcd : c < d) (hbs : b ≤ s) (hsd : s ≤ d) :
    radius a b c d s ∈ Icc c d := by
  rw [radius_of_mem_right a b c d s hab hbd hbs hsd]
  have hq0 : 0 ≤ (s - b) / (d - b) :=
    div_nonneg (sub_nonneg.mpr hbs) (sub_pos.mpr hbd).le
  have hq1 : (s - b) / (d - b) ≤ 1 :=
    (div_le_one (sub_pos.mpr hbd)).mpr (sub_le_sub_right hsd b)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hq0 (sub_pos.mpr hcd).le)
  · have hh := mul_le_mul_of_nonneg_right hq1 (sub_pos.mpr hcd).le
    linarith

/-- Swapping the two interior radii gives the actual inverse radius function. -/
theorem radius_inverse (a b c d s : ℝ)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    radius a c b d (radius a b c d s) = s := by
  rcases le_total s a with hsa | has
  · rw [radius_of_le a b c d s hab hbd hsa, radius_of_le a c b d s hac hcd hsa]
  rcases le_total s b with hsb | hbs
  · have hq := radius_mem_left a b c d s hab hbd hac has hsb
    rw [radius_of_mem_left a c b d _ hac hcd hq.1 hq.2,
      radius_of_mem_left a b c d s hab hbd has hsb]
    field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hac.ne']
    ring
  rcases le_total s d with hsd | hds
  · have hq := radius_mem_right a b c d s hab hbd hcd hbs hsd
    rw [radius_of_mem_right a c b d _ hac hcd hq.1 hq.2,
      radius_of_mem_right a b c d s hab hbd hbs hsd]
    field_simp [sub_ne_zero.mpr hbd.ne', sub_ne_zero.mpr hcd.ne']
    ring
  · rw [radius_of_ge a b c d s hab hbd hds, radius_of_ge a c b d s hac hcd hds]

theorem radius_nonneg (a b c d s : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (hs : 0 ≤ s) :
    0 ≤ radius a b c d s := by
  rcases le_total s a with hsa | has
  · rwa [radius_of_le a b c d s hab hbd hsa]
  rcases le_total s b with hsb | hbs
  · exact ha.trans (radius_mem_left a b c d s hab hbd hac has hsb).1
  rcases le_total s d with hsd | hds
  · exact (ha.trans hac.le).trans (radius_mem_right a b c d s hab hbd hcd hbs hsd).1
  · rwa [radius_of_ge a b c d s hab hbd hds]

theorem radius_pos (a b c d s : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (hs : 0 < s) :
    0 < radius a b c d s := by
  by_contra hn
  have hz : radius a b c d s = 0 :=
    le_antisymm (le_of_not_gt hn) (radius_nonneg a b c d s ha hab hbd hac hcd hs.le)
  have hi := radius_inverse a b c d s hab hbd hac hcd
  rw [hz, radius_of_le a c b d 0 hac hcd ha] at hi
  exact hs.ne' hi.symm

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The supported radial map expressed in terms of actual radial retractions.
There is no division by the vector norm, so the formula handles zero directly. -/
@[expose] def map (a b c d : ℝ) (x : E) : E :=
  x + ((c - b) / (b - a)) • (TauCeti.radialRetraction b x - TauCeti.radialRetraction a x) -
    ((c - b) / (d - b)) • (TauCeti.radialRetraction d x - TauCeti.radialRetraction b x)

@[simp] theorem map_zero (a b c d : ℝ) : map a b c d (0 : E) = 0 := by
  simp [map]

@[simp] theorem map_self (a b d : ℝ) (x : E) : map a b b d x = x := by
  simp [map]

/-- Every point of the actual inner closed ball is fixed, including when a=0. -/
theorem map_of_norm_le (a b c d : ℝ) (hab : a < b) (hbd : b < d)
    (x : E) (hx : ‖x‖ ≤ a) : map a b c d x = x := by
  simp [map, TauCeti.radialRetraction_of_norm_le hx,
    TauCeti.radialRetraction_of_norm_le (hx.trans hab.le),
    TauCeti.radialRetraction_of_norm_le (hx.trans (hab.trans hbd).le)]

theorem map_eq_smul (a b c d : ℝ) (x : E) (hx : x ≠ 0) :
    map a b c d x = (radius a b c d ‖x‖ / ‖x‖) • x := by
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hret (r : ℝ) :
      TauCeti.radialRetraction r x = (min ‖x‖ r / ‖x‖) • x := by
    rw [TauCeti.radialRetraction_def]
    congr 1
    simpa only [div_self hs.ne'] using min_div_div_right hs.le ‖x‖ r
  rw [map, hret b, hret a, hret d]
  calc
    _ = (1 + (c - b) / (b - a) * (min ‖x‖ b / ‖x‖ - min ‖x‖ a / ‖x‖) -
        (c - b) / (d - b) * (min ‖x‖ d / ‖x‖ - min ‖x‖ b / ‖x‖)) • x := by
          module
    _ = (radius a b c d ‖x‖ / ‖x‖) • x := by
      congr 1
      dsimp [radius]
      generalize (c - b) / (b - a) = u
      generalize (c - b) / (d - b) = v
      field_simp [hs.ne']

/-- The output norm is the actual prescribed piecewise affine radius. -/
theorem norm_map (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (x : E) :
    ‖map a b c d x‖ = radius a b c d ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, radius_of_le a b c d 0 hab hbd ha]
  · rw [map_eq_smul a b c d x hx,
      norm_smul_of_nonneg (div_nonneg
        (radius_nonneg a b c d ‖x‖ ha hab hbd hac hcd (norm_nonneg x)) (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Every point outside the outer open ball is fixed, including its boundary. -/
theorem map_of_le_norm (a b c d : ℝ) (hab : a < b) (hbd : b < d)
    (x : E) (hx : d ≤ ‖x‖) : map a b c d x = x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [map_eq_smul a b c d x hx0, radius_of_ge a b c d ‖x‖ hab hbd hx,
    div_self (norm_ne_zero_iff.mpr hx0), one_smul]

/-- The explicitly reversed radial map undoes the original map everywhere. -/
theorem map_inverse (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (x : E) :
    map a c b d (map a b c d x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : 0 < radius a b c d ‖x‖ := radius_pos a b c d ‖x‖ ha hab hbd hac hcd hs
  have hm : map a b c d x ≠ 0 := by
    intro heq
    have hh := norm_map a b c d ha hab hbd hac hcd x
    rw [heq, norm_zero] at hh
    exact hq.ne' hh.symm
  rw [map_eq_smul a c b d _ hm, norm_map a b c d ha hab hbd hac hcd x,
    radius_inverse a b c d ‖x‖ hab hbd hac hcd, map_eq_smul a b c d x hx, smul_smul]
  have hc : (‖x‖ / radius a b c d ‖x‖) * (radius a b c d ‖x‖ / ‖x‖) = 1 := by
    field_simp [hs.ne', hq.ne']
  rw [hc, one_smul]

/-- Joint parameter continuity, including varying inner radius through zero.
The target radius c is unrestricted for continuity of the displayed map. -/
theorem continuous_map_of_parameters {P : Type*} [TopologicalSpace P]
    {a b c d : P → ℝ} {x : P → E}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hx : Continuous x) (ha0 : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) (hbd : ∀ p, b p < d p) :
    Continuous fun p => map (a p) (b p) (c p) (d p) (x p) := by
  have hb0 : ∀ p, 0 ≤ b p := fun p => (ha0 p).trans (hab p).le
  have hd0 : ∀ p, 0 ≤ d p := fun p => (hb0 p).trans (hbd p).le
  exact (hx.add (((hc.sub hb).div (hb.sub ha)
    (fun p => sub_ne_zero.mpr (hab p).ne')).smul
      ((hb.radialRetraction hb0 hx).sub (ha.radialRetraction ha0 hx)))).sub
    (((hc.sub hb).div (hd.sub hb) (fun p => sub_ne_zero.mpr (hbd p).ne')).smul
      ((hd.radialRetraction hd0 hx).sub (hb.radialRetraction hb0 hx)))

/-- The genuine supported radial homeomorphism on the original normed model. -/
@[expose] def homeomorph (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) : E ≃ₜ E where
  toFun := map a b c d
  invFun := map a c b d
  left_inv := map_inverse a b c d ha hab hbd hac hcd
  right_inv := map_inverse a c b d ha hac hcd hab hbd
  continuous_toFun := continuous_map_of_parameters continuous_const continuous_const
    continuous_const continuous_const continuous_id (fun _ => ha) (fun _ => hab) (fun _ => hbd)
  continuous_invFun := continuous_map_of_parameters continuous_const continuous_const
    continuous_const continuous_const continuous_id (fun _ => ha) (fun _ => hac) (fun _ => hcd)

/-- The radius b is sent to c in the original norm. -/
theorem norm_homeomorph_of_norm_eq (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (x : E) (hx : ‖x‖ = b) :
    ‖homeomorph a b c d ha hab hbd hac hcd x‖ = c := by
  rw [show homeomorph a b c d ha hab hbd hac hcd x = map a b c d x from rfl,
    norm_map a b c d ha hab hbd hac hcd x, hx,
    radius_of_mem_left a b c d b hab hbd hab.le le_rfl,
    div_self (sub_ne_zero.mpr hab.ne')]
  ring

/-- The interpolated radius remains strictly between the same two support radii. -/
theorem interpolated_mem (a b c d : ℝ) (hab : a < b) (hbd : b < d)
    (hac : a < c) (hcd : c < d) (t : I) :
    (1 - (t : ℝ)) * b + (t : ℝ) * c ∈ Ioo a d := by
  simpa only [smul_eq_mul] using
    (convex_Ioo (𝕜 := ℝ) a d) ⟨hab, hbd⟩ ⟨hac, hcd⟩
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))

/-- Time t of the supported radial isotopy; its inverse is constructed explicitly. -/
@[expose] def isotopy (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (t : I) : E ≃ₜ E :=
  homeomorph a b ((1 - (t : ℝ)) * b + (t : ℝ) * c) d ha hab hbd
    (interpolated_mem a b c d hab hbd hac hcd t).1
    (interpolated_mem a b c d hab hbd hac hcd t).2

@[simp] theorem isotopy_zero (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (x : E) :
    isotopy a b c d ha hab hbd hac hcd 0 x = x := by
  change map a b ((1 - ((0 : I) : ℝ)) * b + ((0 : I) : ℝ) * c) d x = x
  simp

@[simp] theorem isotopy_one (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (x : E) :
    isotopy a b c d ha hab hbd hac hcd 1 x =
      homeomorph a b c d ha hab hbd hac hcd x := by
  change map a b ((1 - ((1 : I) : ℝ)) * b + ((1 : I) : ℝ) * c) d x =
    map a b c d x
  simp

/-- The entire isotopy fixes the actual inner closed ball. -/
theorem isotopy_of_norm_le (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (t : I) (x : E) (hx : ‖x‖ ≤ a) :
    isotopy a b c d ha hab hbd hac hcd t x = x :=
  map_of_norm_le a b _ d hab hbd x hx

/-- The entire isotopy is the identity outside the actual outer open ball. -/
theorem isotopy_of_le_norm (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (t : I) (x : E) (hx : d ≤ ‖x‖) :
    isotopy a b c d ha hab hbd hac hcd t x = x :=
  map_of_le_norm a b _ d hab hbd x hx

/-- At every time, the norm of each point of the original sphere of radius b
is the interpolated radius; no existence of points on that sphere is assumed. -/
theorem norm_isotopy_of_norm_eq (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (t : I) (x : E) (hx : ‖x‖ = b) :
    ‖isotopy a b c d ha hab hbd hac hcd t x‖ = (1 - (t : ℝ)) * b + (t : ℝ) * c :=
  norm_homeomorph_of_norm_eq a b _ d ha hab hbd
    (interpolated_mem a b c d hab hbd hac hcd t).1
    (interpolated_mem a b c d hab hbd hac hcd t).2 x hx

/-- Forward evaluation is jointly continuous in time and the original vector. -/
theorem continuous_isotopy (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    Continuous fun z : I × E => isotopy a b c d ha hab hbd hac hcd z.1 z.2 := by
  apply continuous_map_of_parameters continuous_const continuous_const
    ?_ continuous_const continuous_snd (fun _ => ha) (fun _ => hab) (fun _ => hbd)
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)

/-- Inverse evaluation is jointly continuous, with the inverse obtained by
swapping the actual current and original interior radii. -/
theorem continuous_isotopy_symm (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    Continuous fun z : I × E => (isotopy a b c d ha hab hbd hac hcd z.1).symm z.2 := by
  apply continuous_map_of_parameters continuous_const ?_ continuous_const
    continuous_const continuous_snd (fun _ => ha)
    (fun z => (interpolated_mem a b c d hab hbd hac hcd z.1).1)
    (fun z => (interpolated_mem a b c d hab hbd hac hcd z.1).2)
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)

/-- The time-preserving total map is a genuine homeomorphism, with the
continuous inverse already constructed from the reversed radius maps. -/
@[expose] def isotopyTotalHomeomorph (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    (I × E) ≃ₜ (I × E) where
  toFun z := (z.1, isotopy a b c d ha hab hbd hac hcd z.1 z.2)
  invFun z := (z.1, (isotopy a b c d ha hab hbd hac hcd z.1).symm z.2)
  left_inv z := Prod.ext rfl
    ((isotopy a b c d ha hab hbd hac hcd z.1).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl
    ((isotopy a b c d ha hab hbd hac hcd z.1).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk (continuous_isotopy a b c d ha hab hbd hac hcd)
  continuous_invFun := continuous_fst.prodMk
    (continuous_isotopy_symm a b c d ha hab hbd hac hcd)

end Model

end Smoothability.SupportedRadial
