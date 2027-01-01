/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Closure
import RicciFlow.Bamler.Structure.Box218Closure

/-! # Theorem 15.28(a) in slice form: one Minkowski producer for boxes 2.16′, 2.18, 2.18(e)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`, l.4988–4995), Claim 22.9(c) (`Cl_HK_no_drift`, l.7575 ff.,
proof l.7600–7602), (`eq_dim_SS_star`) at l.7603–7606, Theorem 2.16(d) (l.724–726) and the
sentence of Theorem 2.18 (l.769) that `(X, d)` satisfies 2.16(d)–(f).

## The two consumers

* `Box216MinkowskiStatement` (box 2.16′, binder `hMink`, `Box216Closure.lean`): Ricci-flat
  regular part, a static identification `S : Box216Star L`; conclusion
  `dim_𝓜 (X ∖ ι(R)) ≤ n - 4`.
* `Box218MinkowskiStatement` (boxes 2.18 and 2.18(e), binder `hmink`, `Box218Closure.lean`):
  constant pointed Nash entropy, a soliton model `Sm` and a singular space structure `reg` with
  `ℛ_t = φ_t⁻¹(ι(R))`; conclusion `dim_𝓜 (X ∖ ι(R)) ≤ n - 4`.

In both, `X ∖ ι(R)` is the image of the singular slice `𝒮_t` under a surjective homothety
`(𝒳_t, d_t) → (X, d)` (factor `1` for the static model, `|t|^{-1/2}` for the soliton model).
So both follow from one producer, `Thm1528ModelMinkowskiStatement`, the Minkowski bound for any
such homothetic image (`box216Mink_of_thm1528a`, `box218Mink_of_thm1528a`).

## Closure of the producer

`thm1528ModelMinkowski_of_slice`: the producer follows from ONE named child,
`SingularSliceMinkowskiStatement` (`dim_𝓜 𝒮_t ≤ n - 4` intrinsically, in `(𝒳_t, d_t)`, under
`Ric ≡ 0` on `ℛ` or constant `𝒩_{x_∞}`), and the proved metric lemma
`hasMinkowskiDimLE_image_of_homothety` (Minkowski bounds pass through surjective homotheties).

No route through B1, `NashRowOriginalRadius*` or `hstar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Minkowski bounds under homotheties -/

/-- **Minkowski bounds pass through surjective homotheties.** If `dist (f a) (f b) = c dist a b`
with `c > 0` and `f` is onto, then `dim_𝓜 S ≤ d` implies `dim_𝓜 f(S) ≤ d`. A cover of `S ∩ K` by
balls of radius `r / c` (or `1` when `r > c`) maps to a cover of `f(S) ∩ K'` by balls of radius
`r`, with `K = f⁻¹(K')` compact; the count changes by the factor `c^{d'} + 1`. -/
theorem hasMinkowskiDimLE_image_of_homothety {α β : Type*} [MetricSpace α] [MetricSpace β]
    {S : Set α} {d : ℝ} (f : α → β) {c : ℝ} (hc : 0 < c) (hf : Function.Surjective f)
    (hdist : ∀ a b, dist (f a) (f b) = c * dist a b) (hS : HasMinkowskiDimLE S d) :
    HasMinkowskiDimLE (f '' S) d := by
  classical
  set g : β → α := Function.surjInv hf with hg
  have hfg : ∀ y, f (g y) = y := Function.surjInv_eq hf
  have hgl : LipschitzWith (Real.toNNReal c⁻¹) g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hdist (g x) (g y)
    rw [hfg, hfg] at h
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), h, ← mul_assoc, inv_mul_cancel₀ hc.ne',
      one_mul]
  intro K' hK' d' hdd'
  obtain ⟨C, hC⟩ := hS (g '' K') (hK'.image hgl.continuous) d' hdd'
  have hC0 : 0 ≤ C := by
    obtain ⟨F, hF, -⟩ := hC 1 one_pos le_rfl
    simpa using (Nat.cast_nonneg F.card).trans hF
  refine ⟨C * (c ^ d' + 1), fun r hr0 hr1 => ?_⟩
  have hcd : 0 < c ^ d' := Real.rpow_pos_of_pos hc d'
  have hrd : 0 < r ^ (-d') := Real.rpow_pos_of_pos hr0 _
  -- the radius used upstairs
  set ρ : ℝ := min (r / c) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (div_pos hr0 hc) one_pos
  have hcρ : c * ρ ≤ r := by
    calc c * ρ ≤ c * (r / c) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
      _ = r := by field_simp
  obtain ⟨F, hF, hcov⟩ := hC ρ hρ0 (min_le_right _ _)
  refine ⟨F.image f, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hF.trans ?_)
    rcases le_or_gt (r / c) 1 with hrc | hrc
    · rw [hρ, min_eq_left hrc, Real.div_rpow hr0.le hc.le, Real.rpow_neg hc.le,
        div_inv_eq_mul]
      nlinarith [mul_nonneg hC0 hrd.le]
    · rw [hρ, min_eq_right hrc.le, Real.one_rpow, mul_one]
      have hcr : c < r := by rwa [one_lt_div hc] at hrc
      have key : 1 ≤ (c ^ d' + 1) * r ^ (-d') := by
        rcases le_or_gt 0 d' with hd | hd
        · have : 1 ≤ r ^ (-d') :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
          nlinarith
        · have h1 : c ^ (-d') ≤ r ^ (-d') := Real.rpow_le_rpow hc.le hcr.le (by linarith)
          have h2 : c ^ d' * c ^ (-d') = 1 := by
            rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
          nlinarith
      nlinarith
  · rintro y ⟨⟨x, hxS, rfl⟩, hyK⟩
    have hxK : x ∈ g '' K' := by
      refine ⟨f x, hyK, ?_⟩
      have h := hdist (g (f x)) x
      rw [hfg, dist_self] at h
      exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc.ne')
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hcov ⟨hxS, hxK⟩)
    refine mem_iUnion₂.mpr ⟨f z, Finset.mem_image_of_mem f hzF, ?_⟩
    rw [mem_ball, hdist]
    rw [mem_ball] at hxz
    calc c * dist x z < c * ρ := mul_lt_mul_of_pos_left hxz hc
      _ ≤ r := hcρ

/-! ## The shared producer and its child -/

/-- The singular part `𝒮_t = 𝒳_t ∖ ℛ_t` of a slice of a non-collapsed limit. -/
def noncollapsedSingularSlice {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times) : Set (L.flow.Slice t) :=
  {y | (⟨t, y⟩ : L.flow.SpaceTime) ∉ L.flow.regularPart}

/-- **Child: `dim_𝓜 𝒮_t ≤ n - 4` in the slice `(𝒳_t, d_t)`, under the hypothesis of 2.16 or of
2.18.** *Source:* Theorem 15.28(a) at `Δ = 4` (l.4991–4995; Assumption 15.6 at `Δ = 4` by
`Cor_working_ass_holds`, l.5997) and Claim 22.9(c) (l.7600–7602) give (`eq_dim_SS_star`)
(l.7603–7606) in the static case; the proof of 2.18 (l.7649–7664) repeats this along
trajectories of `∂_𝔱 - ∇f` with `f ≤ ε⁻¹`.
*Why true:* by 15.28(a), `𝒮* ∩ P*(x_∞; A, -T)` is covered by `N ≤ C r^{-n-2+4-ε}` sets
`P*(x'_i; r)`; by Claim 22.9(c) each meets the slice `𝒳_t` in a `d_t`-ball of radius `C r`, and
since `𝒮 = 𝒮_X × (-T_∞, 0)` (2.16(b), 2.18(b)), every slice `t_k` of a family of `≍ r⁻²` times
`3 r²` apart meets `≳ N_t(C r)` of these sets, each meeting at most one of these slices; hence
`N_t(C r) ≲ r^{2} N ≤ C r^{-(n-4)-ε}` on compact sets. Equivalently: Theorem 2.16(a),(b),(d)
(resp. 2.18(a),(b) and "(X, d) satisfies 2.16(d)") identify `(𝒮_t, d_t)` homothetically with
`𝒮_X`, of Minkowski dimension `≤ n - 4`. For `n < 4` the bound says `𝒮_t = ∅` (the printed count
`C r^{1-ε}`, `n = 3`, tends to `0`). The disjunction is only the hypotheses of the two theorems;
no time slice bound is claimed for general limits (a neckpinch slice has `dim 𝒮_t = n - 2`). -/
def SingularSliceMinkowskiStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    (L.regSpacetime.IsRicciFlat ∨
      ∃ W : ℝ, ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ t : L.limit.times, HasMinkowskiDimLE (noncollapsedSingularSlice L t) ((n : ℝ) - 4)

/-- **Shared producer: Theorem 15.28(a) in the form of boxes 2.16′, 2.18 and 2.18(e).** Under
`Ric ≡ 0` on `ℛ` (2.16) or constant `𝒩_{x_∞}` (2.18): if a surjective homothety
`Φ : (𝒳_t, d_t) → (X, d)` (factor `c > 0`) carries `ℛ_t` exactly onto `A`, then
`dim_𝓜 (X ∖ A) ≤ n - 4`.
*Source:* (`eq_dim_SS_star`) l.7603–7606 (from Claim 22.9(c) and Theorem 15.28(a)); 2.16(d),
l.724–726; 2.18, l.769.
*Why true:* `X ∖ A = Φ(𝒮_t)`, so this is `SingularSliceMinkowskiStatement` transported by the
homothety (`thm1528ModelMinkowski_of_slice`). -/
def Thm1528ModelMinkowskiStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    (L.regSpacetime.IsRicciFlat ∨
      ∃ W : ℝ, ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (X : Type) [MetricSpace X] (A : Set X) (t : L.limit.times) (Φ : L.flow.Slice t → X)
      (c : ℝ), 0 < c → Function.Surjective Φ → (∀ a b, dist (Φ a) (Φ b) = c * dist a b) →
      (∀ y, (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Φ y ∈ A) →
      HasMinkowskiDimLE Aᶜ ((n : ℝ) - 4)

/-- **The producer over its child.** -/
theorem thm1528ModelMinkowski_of_slice (h : SingularSliceMinkowskiStatement) :
    Thm1528ModelMinkowskiStatement := by
  intro n _ Y₀ τ₀ Tinf L hL X _ A t Φ c hc hΦ hdist hreg
  have himage : Φ '' noncollapsedSingularSlice L t = Aᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ hA
      exact hy ((hreg y).mpr hA)
    · intro hx
      obtain ⟨y, rfl⟩ := hΦ x
      exact ⟨y, fun hr => hx ((hreg y).mp hr), rfl⟩
  rw [← himage]
  exact hasMinkowskiDimLE_image_of_homothety Φ hc hΦ hdist (h L hL t)

/-! ## The two box binders -/

/-- A time of the limit flow (the time set `(-T_∞, 0)` is nonempty). -/
theorem NoncollapsedRFLimit.nonempty_times {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) : Nonempty L.limit.times :=
  L.nontrivial.nonempty.to_subtype

/-- **Box 2.16′ binder `hMink` from the shared producer** (static model: factor `1`). -/
theorem box216Mink_of_thm1528a (h : Thm1528ModelMinkowskiStatement) :
    Box216MinkowskiStatement := by
  intro n _ Y₀ τ₀ Tinf L hRic S
  obtain ⟨t⟩ := L.nonempty_times
  exact h L (Or.inl hRic) S.X (range S.ι) t (S.Sm.slice t) 1 one_pos
    (S.Sm.slice t).surjective (fun a b => by rw [one_mul, (S.Sm.slice t).dist_eq])
    (fun y => S.regular_iff t y)

/-- **Boxes 2.18 and 2.18(e) binder `hmink` from the shared producer** (soliton model: factor
`|t|^{-1/2}`). -/
theorem box218Mink_of_thm1528a (h : Thm1528ModelMinkowskiStatement) :
    Box218MinkowskiStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hreg
  obtain ⟨t⟩ := L.nonempty_times
  have hs : 0 < (solitonScale (t : ℝ) : ℝ) := solitonScale_pos (hI.neg t.2)
  refine h L (Or.inr ⟨W, hW⟩) X (range reg.ι) t (Sm.phi t) (solitonScale (t : ℝ) : ℝ)⁻¹
    (inv_pos.mpr hs) (fun x => ⟨Sm.phiInv t x, Sm.phi_phiInv t x⟩) (fun a b => ?_)
    (fun y => hreg t y)
  rw [Sm.dist_eq t a b, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- Both box binders from the single child `SingularSliceMinkowskiStatement`. -/
theorem boxMink_of_singularSlice (h : SingularSliceMinkowskiStatement) :
    Box216MinkowskiStatement ∧ Box218MinkowskiStatement :=
  ⟨box216Mink_of_thm1528a (thm1528ModelMinkowski_of_slice h),
    box218Mink_of_thm1528a (thm1528ModelMinkowski_of_slice h)⟩

end RicciFlow.Bamler.Structure
