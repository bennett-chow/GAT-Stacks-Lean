/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ReferenceMetric

/-! # Realizing the reference from the classical distance profiles

Chow, Chu, Glickenstein, Guenther, Isenberg, Ivey, Knopf, Lu, Luo and Ni,
*The Ricci Flow: Techniques and Applications, Part I*, Chapter 1, Section 4,
Theorem 1.35, Remark 1.36 and Lemma 1.37, construct the Bryant solution, prove
its curvature signs, and estimate its warping profile and its first two derivatives.
Their orbit dimension is three here, and their soliton potential is the negative of
the increasing potential in this development.

The smooth distance-coordinate warping is odd at the tip, and the potential is even.
Hassler Whitney, *Differentiable even functions*, Duke Math. J. 10 (1943), 159–160,
Theorems 1–2, identifies these local smooth germs with `r a(r²)` and `v(r²)`.
Only these germs at the tip are needed below. The entire positive half-line is
determined by the distance model, including every asymptotic estimate.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint

/-- Local squared-distance smoothness of the two signed profiles at the geometric tip. -/
def SmoothSquareGerms (b f : ℝ → ℝ) : Prop :=
  ∃ (a v : ℝ → ℝ) (d : ℝ), 0 < d ∧ ContDiffOn ℝ ∞ a (Ioo (-d) d) ∧
    ContDiffOn ℝ ∞ v (Ioo (-d) d) ∧
    ∀ᶠ r in 𝓝 0, b r = r * a (r ^ 2) ∧ f r = v (r ^ 2)

/-- A smooth extension parameter that fixes nonnegative values and takes negative
values into an arbitrarily small one-sided neighborhood of the physical region. -/
private theorem exists_collar {d : ℝ} (hd : 0 < d) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s ≥ 0, σ s = s) ∧
      (∀ s, -d < σ s) ∧ ∀ s ≤ 0, σ s ≤ 0 := by
  let χ (s : ℝ) := Real.smoothTransition ((s + d) / d)
  let σ (s : ℝ) := s * χ s
  refine ⟨σ, contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)), ?_, ?_, ?_⟩
  · intro s hs
    have hχ : χ s = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))
    simp [σ, hχ]
  · intro s
    by_cases h : s ≤ -d
    · have hχ : χ s = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      simp only [σ, hχ, mul_zero, neg_lt_zero]
      exact hd
    · rcases le_total s 0 with hs | hs
      · exact (lt_of_not_ge h).trans_le (le_mul_of_le_one_right hs (Real.smoothTransition.le_one _))
      · exact (neg_lt_zero.mpr hd).trans_le (mul_nonneg hs (Real.smoothTransition.nonneg _))
  · intro s hs
    exact mul_nonpos_of_nonpos_of_nonneg hs (Real.smoothTransition.nonneg _)

private theorem radial_warp_factor_tip {b a : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ a 0)
    (hb : b =ᶠ[𝓝 0] (fun r => r * a (r ^ 2))) :
    deriv b 0 = a 0 := by
  have ha : ContDiffAt ℝ ∞ a ((fun r : ℝ => r ^ 2) 0) := by simpa using hs
  have hsm : DifferentiableAt ℝ (fun r : ℝ => a (r ^ 2)) 0 :=
    (ha.comp (f := fun r : ℝ => r ^ 2) 0 (contDiffAt_id.pow 2)).differentiableAt (by simp)
  simpa using (((hasDerivAt_id (0 : ℝ)).mul hsm.hasDerivAt).congr_of_eventuallyEq hb).deriv

/-- Assembly of the exact reference of the uniqueness theorem from its classical signed
distance profiles and their local tip regularity. No sign or growth on negative squared
distance is imposed on the input, and the resulting physical profiles agree everywhere. -/
theorem BryantModel.exists_of_distance_profiles {b f : ℝ → ℝ} (h : RadialModel b f)
    (hodd : Function.Odd b) (heven : Function.Even f) (htip : SmoothSquareGerms b f) :
    ∃ m : BryantModel, m.warp = b ∧ m.radialPotential = f := by
  obtain ⟨a, v, d, hd, ha, hv, he⟩ := htip
  have hU : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have hat := ha.contDiffAt (Ioo_mem_nhds hU.1 hU.2)
  have hvt := hv.contDiffAt (Ioo_mem_nhds hU.1 hU.2)
  have ha0 : a 0 = 1 := (radial_warp_factor_tip hat (he.mono fun _ h => h.1)).symm.trans
    h.warp_slope_tip
  have hoa : 0 < a 0 := ha0 ▸ one_pos
  have hn := hat.continuousAt.eventually (Ioi_mem_nhds hoa)
  obtain ⟨d', hd', hpos⟩ := Metric.mem_nhds_iff.mp hn
  let ε := min d d'
  have hε : 0 < ε := lt_min hd hd'
  obtain ⟨σ, hσ, hσid, hσl, hσu⟩ := exists_collar hε
  have hmem {s : ℝ} (hs : s ≤ 0) : σ s ∈ Ioo (-d) d :=
    ⟨(neg_le_neg (min_le_left ..)).trans_lt (hσl s), (hσu s hs).trans_lt hd⟩
  have haa {s : ℝ} (hs : s ≤ 0) : 0 < a (σ s) := by
    apply hpos
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_le_neg (min_le_right ..)).trans_lt (hσl s), (hσu s hs).trans_lt hd'⟩
  let A (s : ℝ) := if 0 < s then b (√s) / √s else a (σ s)
  let V (s : ℝ) := if 0 < s then f (√s) else v (σ s)
  have he' : ∀ᶠ s in 𝓝 (0 : ℝ), A s = a (σ s) ∧ V s = v (σ s) := by
    have hh : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
    filter_upwards [hh.eventually he] with s hs
    by_cases hp : 0 < s
    · have hr := (Real.sqrt_pos.mpr hp).ne'
      simp only [A, V, ite_eq_left hp, hσid s hp.le, hs.1, hs.2, Real.sq_sqrt hp.le]
      exact ⟨by field_simp, trivial⟩
    · simp only [A, V, ite_eq_right hp, and_self]
  have hA : ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ V := by
    suffices hAll : ∀ s, ContDiffAt ℝ ∞ A s ∧ ContDiffAt ℝ ∞ V s from
      ⟨contDiff_iff_contDiffAt.mpr fun s => (hAll s).1,
        contDiff_iff_contDiffAt.mpr fun s => (hAll s).2⟩
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hS := Ioo_mem_nhds (hmem hs.le).1 (hmem hs.le).2
      refine ⟨((ha.contDiffAt hS).comp s hσ.contDiffAt).congr_of_eventuallyEq ?_,
        ((hv.contDiffAt hS).comp s hσ.contDiffAt).congr_of_eventuallyEq ?_⟩
      · filter_upwards [Iio_mem_nhds hs] with t ht using ite_eq_right (not_lt_of_ge ht.le)
      · filter_upwards [Iio_mem_nhds hs] with t ht using ite_eq_right (not_lt_of_ge ht.le)
    · have h1 : ContDiffAt ℝ ∞ a (σ 0) := by simpa only [hσid 0 le_rfl] using hat
      have h2 : ContDiffAt ℝ ∞ v (σ 0) := by simpa only [hσid 0 le_rfl] using hvt
      exact ⟨(h1.comp 0 hσ.contDiffAt).congr_of_eventuallyEq (he'.mono fun _ hz => hz.1),
        (h2.comp 0 hσ.contDiffAt).congr_of_eventuallyEq (he'.mono fun _ hz => hz.2)⟩
    · have hroot := Real.contDiffAt_sqrt (n := ∞) hs.ne'
      refine ⟨(((h.smooth_warp.contDiffAt.comp s hroot).div hroot
        (Real.sqrt_pos.mpr hs).ne')).congr_of_eventuallyEq ?_,
        (h.smooth_potential.contDiffAt.comp s hroot).congr_of_eventuallyEq ?_⟩
      · filter_upwards [Ioi_mem_nhds hs] with t ht using ite_eq_left ht
      · filter_upwards [Ioi_mem_nhds hs] with t ht using ite_eq_left ht
  have hunit : A 0 = 1 := by simp [A, hσid 0 le_rfl, ha0]
  have hApos (s : ℝ) : 0 < A s := by
    by_cases hs : 0 < s
    · have hp := Real.sqrt_pos.mpr hs
      simpa only [A, ite_eq_left hs] using div_pos (h.warp_pos _ hp) hp
    · simpa only [A, ite_eq_right hs] using haa (le_of_not_gt hs)
  have H (r : ℝ) (hr : 0 < r) : r * A (r ^ 2) = b r ∧ V (r ^ 2) = f r := by
    simp only [A, V, ite_eq_left (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
    exact ⟨by field_simp, trivial⟩
  have h0 := he.self_of_nhds
  have hwarp : radialProfileWarping A = b := by
    funext r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hh := (H (-r) (neg_pos.mpr hr)).1
      rw [hodd r, neg_sq, neg_mul] at hh
      exact neg_injective hh
    · simp [radialProfileWarping, h.warp_tip]
    · exact (H r hr).1
  have hpotential : (fun r : ℝ => V (r ^ 2)) = f := by
    funext r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simpa only [heven r, neg_sq] using (H (-r) (neg_pos.mpr hr)).2
    · simpa [V, hσid 0 le_rfl] using h0.2.symm
    · exact (H r hr).2
  let m : BryantModel := ⟨A, V, hA.1, hA.2, hunit, hApos, hwarp ▸ hpotential ▸ h⟩
  exact ⟨m, hwarp, hpotential⟩

end BryantBlueprint
