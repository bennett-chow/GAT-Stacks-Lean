/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic
import Mathlib.Analysis.Real.Sqrt
/-! # Full finite and infinite-radius ordinary parabolic neighborhoods
The actual slice distance, worldlines and relative open time window extend the
ordinary positive finite-radius definition exactly. Normalized smaller-radius
neighborhoods exhaust this set and give its full unscathedness. This is the
geometric exhaustion input for corrected Bamler III Lem_tdrrm(g), preserving
Bamler II pre-Theorem9.24 compactness of strictly smaller slice balls.
-/
set_option autoImplicit false
open Set
open scoped ENNReal
namespace RicciFlow.Geometry.RicciFlowSpacetime
private theorem exists_radius_for_two_bounds {L d : ℝ≥0∞} {a b : ℝ}
    (hL : 0 < L) (hd : d < L)
    (ha : ENNReal.ofReal a < L ^ (2 : ℕ)) (hb : ENNReal.ofReal b < L ^ (2 : ℕ)) :
    ∃ r > 0, ENNReal.ofReal r < L ∧ d < ENNReal.ofReal r ∧ a < r ^ 2 ∧ b < r ^ 2 := by
  let q := max 0 (max d.toReal (max (Real.sqrt a) (Real.sqrt b)))
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq : ENNReal.ofReal q < L := by
    by_cases htop : L = ∞
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · have hl : 0 < L.toReal := ENNReal.toReal_pos hL.ne' htop
      have hp : ENNReal.ofReal (L.toReal ^ 2) = L ^ (2 : ℕ) := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
      have ha' : a < L.toReal ^ 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hl)).mp (ha.trans_eq hp.symm)
      have hb' : b < L.toReal ^ 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hl)).mp (hb.trans_eq hp.symm)
      apply (ENNReal.ofReal_lt_iff_lt_toReal hq0 htop).mpr
      exact max_lt hl (max_lt ((ENNReal.toReal_lt_toReal hd.ne_top htop).mpr hd)
        (max_lt ((Real.sqrt_lt' hl).mpr ha') ((Real.sqrt_lt' hl).mpr hb')))
  obtain ⟨r, _, hqr, hrL⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
  have hqr' : q < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0).mp hqr
  have hrd : d.toReal < r :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hqr'
  have hra : Real.sqrt a < r :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hqr'
  have hrb : Real.sqrt b < r :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hqr'
  refine ⟨r, hq0.trans_lt hqr', hrL, ?_, Real.lt_sq_of_sqrt_lt hra, Real.lt_sq_of_sqrt_lt hrb⟩
  rw [← ENNReal.ofReal_toReal hd.ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff (hq0.trans_lt hqr')).mpr hrd
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  (𝓢 : RicciFlowSpacetime I 𝓜)
/-- The ordinary open parabolic neighborhood with an extended spatial radius and
its squared past duration, described by actual slice distances and worldlines. -/
def extendedOpenParabolicNbhd (x : 𝓜) (L : ℝ≥0∞) (Tp : ℝ) : Set 𝓜 :=
  {z | ∃ y, 𝓢.time y = 𝓢.time x ∧ 𝓢.sliceEDist (𝓢.time x) x y < L ∧
    𝓢.SurvivesTo y (𝓢.time z) z ∧
    ENNReal.ofReal (𝓢.time x - 𝓢.time z) < L ^ (2 : ℕ) ∧
    𝓢.time z < 𝓢.time x + Tp}
/-- Unscathedness for the extended-radius neighborhood: compact strictly smaller
finite slice balls and survival at every actual admitted time in its open window. -/
def IsExtendedOpenUnscathed (x : 𝓜) (L : ℝ≥0∞) (Tp : ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → ENNReal.ofReal r < L →
    IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x r))) ∧
  ∀ y, 𝓢.time y = 𝓢.time x → 𝓢.sliceEDist (𝓢.time x) x y < L →
    ∀ t ∈ I, ENNReal.ofReal (𝓢.time x - t) < L ^ (2 : ℕ) →
      t < 𝓢.time x + Tp → t ∈ 𝓢.survivalTimes y

/-- At every positive finite radius this is exactly the existing ordinary neighborhood. -/
theorem extendedOpenParabolicNbhd_ofReal (x : 𝓜) {R : ℝ} (hR : 0 < R) (Tp : ℝ) :
    𝓢.extendedOpenParabolicNbhd x (ENNReal.ofReal R) Tp =
      𝓢.openParabolicNbhd x R (R ^ 2) Tp := by
  ext z
  constructor
  · rintro ⟨y, htime, hd, hyz, hm, hp⟩
    rw [← ENNReal.ofReal_pow hR.le] at hm
    have hm' := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hR)).mp hm
    exact ⟨𝓢.mem_parabolicNbhd.2 ⟨y, ⟨htime, hd⟩, 𝓢.time z,
      ⟨by linarith, hp.le⟩, hyz⟩, by linarith, hp⟩
  · intro hz
    obtain ⟨y, hy, t, _, hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz.1
    refine ⟨y, hy.1, hy.2, ?_, ?_, hz.2.2⟩
    · simpa only [← hyz.time_eq] using hyz
    · rw [← ENNReal.ofReal_pow hR.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hR)).mpr (by linarith [hz.2.1])

/-- The extended unscathedness predicate agrees with the existing finite-radius one. -/
theorem isExtendedOpenUnscathed_ofReal_iff (x : 𝓜) {R : ℝ} (hR : 0 < R) (Tp : ℝ) :
    𝓢.IsExtendedOpenUnscathed x (ENNReal.ofReal R) Tp ↔
      𝓢.IsOpenUnscathed x R (R ^ 2) Tp := by
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun y hy t ht => ?_⟩
    · by_cases hpos : 0 < r
      · exact h.1 r hpos ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hr)
      · have he : 𝓢.sliceBall x r = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          have hh := hy.2
          rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hpos)] at hh
          exact (not_lt_of_ge bot_le) hh
        rw [he, preimage_empty, closure_empty]
        exact isCompact_empty
    · apply h.2 y hy.1 hy.2 t ht.2 _ ht.1.2
      rw [← ENNReal.ofReal_pow hR.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hR)).mpr (by linarith [ht.1.1])
  · intro h
    refine ⟨fun r _ hr => h.1 r ((ENNReal.ofReal_lt_ofReal_iff hR).mp hr), ?_⟩
    intro y htime hd t ht hm hp
    rw [← ENNReal.ofReal_pow hR.le] at hm
    have hm' := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hR)).mp hm
    exact h.2 y ⟨htime, hd⟩ ⟨⟨by linarith, hp⟩, ht⟩

/-- Compatible normalized finite-radius neighborhoods exhaust the full extended one. -/
theorem extendedOpenParabolicNbhd_eq_iUnion (x : 𝓜) {L : ℝ≥0∞} {Tp : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp ≤ L ^ (2 : ℕ)) :
    𝓢.extendedOpenParabolicNbhd x L Tp =
      ⋃ r : ℝ, ⋃ (_ : 0 < r), ⋃ (_ : ENNReal.ofReal r < L),
        𝓢.openParabolicNbhd x r (r ^ 2) (min (r ^ 2) Tp) := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, htime, hd, hyz, hm, hzp⟩
    have hforward : ENNReal.ofReal (𝓢.time z - 𝓢.time x) < L ^ (2 : ℕ) :=
      ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)).trans_le hpL
    obtain ⟨r, hr, hrL, hdr, hmr, hpr⟩ := exists_radius_for_two_bounds hL hd hm hforward
    have hpf : 𝓢.time z < 𝓢.time x + min (r ^ 2) Tp := by
      rw [add_min]; exact lt_min (by linarith) hzp
    exact ⟨r, hr, hrL, 𝓢.mem_parabolicNbhd.2 ⟨y, ⟨htime, hdr⟩, 𝓢.time z,
      ⟨by linarith, hpf.le⟩, hyz⟩, by linarith, hpf⟩
  · rintro ⟨r, hr, hrL, hz⟩
    obtain ⟨y, hy, t, _, hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz.1
    refine ⟨y, hy.1, hy.2.trans hrL, ?_, ?_, ?_⟩
    · simpa only [← hyz.time_eq] using hyz
    · have hh : ENNReal.ofReal (𝓢.time x - 𝓢.time z) < ENNReal.ofReal (r ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr)).mpr (by linarith [hz.2.1])
      exact hh.trans_le ((ENNReal.ofReal_pow hr.le 2).trans_le (pow_le_pow_left' hrL.le 2))
    · linarith [hz.2.2, min_le_right (r ^ 2) Tp]

/-- Actual normalized unscathed neighborhoods give full extended-radius unscathedness. -/
theorem isExtendedOpenUnscathed_of_normalized (x : 𝓜) {L : ℝ≥0∞} {Tp : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp ≤ L ^ (2 : ℕ))
    (hu : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < L →
      𝓢.IsOpenUnscathed x r (r ^ 2) (min (r ^ 2) Tp)) :
    𝓢.IsExtendedOpenUnscathed x L Tp := by
  refine ⟨?_, ?_⟩
  · intro r hr hrL
    obtain ⟨s, _, hrs, hsL⟩ := ENNReal.lt_iff_exists_real_btwn.mp hrL
    have hrs' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hrs
    exact (hu s (hr.trans hrs') hsL).1 r hrs'
  · intro y htime hd t ht hm htp
    have hforward : ENNReal.ofReal (t - 𝓢.time x) < L ^ (2 : ℕ) :=
      ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)).trans_le hpL
    obtain ⟨r, hr, hrL, hdr, hmr, hpr⟩ := exists_radius_for_two_bounds hL hd hm hforward
    apply (hu r hr hrL).2 y ⟨htime, hdr⟩
    refine ⟨⟨by linarith, ?_⟩, ht⟩
    rw [add_min]
    exact lt_min (by linarith) htp

/-- Every lower finite-radius threshold gives the same normalized exhaustion. -/
theorem extendedOpenParabolicNbhd_eq_iUnion_gt (x : 𝓜) {L : ℝ≥0∞} {Tp r0 : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp ≤ L ^ (2 : ℕ))
    (hr0 : ENNReal.ofReal r0 < L) :
    𝓢.extendedOpenParabolicNbhd x L Tp =
      ⋃ r : ℝ, ⋃ (_ : max 0 r0 < r), ⋃ (_ : ENNReal.ofReal r < L),
        𝓢.openParabolicNbhd x r (r ^ 2) (min (r ^ 2) Tp) := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, htime, hd, hyz, hm, hzp⟩
    have hf : ENNReal.ofReal (𝓢.time z - 𝓢.time x) < L ^ (2 : ℕ) :=
      ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)).trans_le hpL
    obtain ⟨r, hr, hrL, hdr, hmr, hpr⟩ :=
      exists_radius_for_two_bounds hL (max_lt hd hr0) hm hf
    have h0r : r0 < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp
      ((le_max_right _ _).trans_lt hdr)
    have hpf : 𝓢.time z < 𝓢.time x + min (r ^ 2) Tp := by
      rw [add_min]; exact lt_min (by linarith) hzp
    exact ⟨r, max_lt hr h0r, hrL, 𝓢.mem_parabolicNbhd.2
      ⟨y, ⟨htime, (le_max_left _ _).trans_lt hdr⟩, 𝓢.time z,
        ⟨by linarith, hpf.le⟩, hyz⟩, by linarith, hpf⟩
  · rintro ⟨r, hr, hrL, hz⟩
    rw [𝓢.extendedOpenParabolicNbhd_eq_iUnion x hL hp hpL]
    exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr
      ⟨(le_max_left _ _).trans_lt hr, mem_iUnion.mpr ⟨hrL, hz⟩⟩⟩

/-- Under the strict future guard, larger radii already have the full future height. -/
theorem extendedOpenParabolicNbhd_eq_iUnion_future (x : 𝓜) {L : ℝ≥0∞} {Tp r0 : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp < L ^ (2 : ℕ))
    (hr0 : ENNReal.ofReal r0 < L) :
    𝓢.extendedOpenParabolicNbhd x L Tp =
      ⋃ r : ℝ, ⋃ (_ : max 0 r0 < r), ⋃ (_ : ENNReal.ofReal r < L),
        ⋃ (_ : Tp < r ^ 2), 𝓢.openParabolicNbhd x r (r ^ 2) Tp := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, htime, hd, hyz, hm, hzp⟩
    obtain ⟨r, hr, hrL, hdr, hmr, hpr⟩ :=
      exists_radius_for_two_bounds hL (max_lt hd hr0) hm hpL
    have h0r : r0 < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp
      ((le_max_right _ _).trans_lt hdr)
    exact ⟨r, max_lt hr h0r, hrL, hpr, 𝓢.mem_parabolicNbhd.2
      ⟨y, ⟨htime, (le_max_left _ _).trans_lt hdr⟩, 𝓢.time z,
        ⟨by linarith, hzp.le⟩, hyz⟩, by linarith, hzp⟩
  · rintro ⟨r, hr, hrL, hpr, hz⟩
    rw [𝓢.extendedOpenParabolicNbhd_eq_iUnion x hL hp hpL.le]
    exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨(le_max_left _ _).trans_lt hr,
      mem_iUnion.mpr ⟨hrL, by simpa only [min_eq_right hpr.le] using hz⟩⟩⟩

/-- A set containing every normalized finite neighborhood contains the full one. -/
theorem extendedOpenParabolicNbhd_subset_of_normalized (x : 𝓜) {L : ℝ≥0∞} {Tp : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp ≤ L ^ (2 : ℕ))
    {U : Set 𝓜} (hU : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < L →
      𝓢.openParabolicNbhd x r (r ^ 2) (min (r ^ 2) Tp) ⊆ U) :
    𝓢.extendedOpenParabolicNbhd x L Tp ⊆ U := by
  rw [𝓢.extendedOpenParabolicNbhd_eq_iUnion x hL hp hpL]
  exact iUnion_subset fun r => iUnion_subset fun hr => iUnion_subset fun hrL => hU r hr hrL

/-- Guarded death at the stabilized endpoint passes to every point of the full neighborhood. -/
theorem not_survives_of_extendedOpenParabolicNbhd (x : 𝓜) {L : ℝ≥0∞} {Tp : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp < L ^ (2 : ℕ))
    (hd : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < L → Tp < r ^ 2 →
      ∀ z ∈ 𝓢.openParabolicNbhd x r (r ^ 2) Tp,
        𝓢.time x + Tp ∉ 𝓢.survivalTimes z) :
    ∀ z ∈ 𝓢.extendedOpenParabolicNbhd x L Tp,
      𝓢.time x + Tp ∉ 𝓢.survivalTimes z := by
  intro z hz
  rw [𝓢.extendedOpenParabolicNbhd_eq_iUnion_future x hL hp hpL
    (show ENNReal.ofReal (0 : ℝ) < L by simpa only [ENNReal.ofReal_zero] using hL)] at hz
  simp only [mem_iUnion, exists_prop, max_self] at hz
  obtain ⟨r, hr, hrL, hpr, hz⟩ := hz
  exact hd r hr hrL hpr z hz

/-- Vanishing on strictly smaller balls passes from all stabilized finite-radius outputs. -/
theorem supTendstoZero_of_stabilized_radii (x : 𝓜) {L : ℝ≥0∞} {Tp : ℝ}
    (hL : 0 < L) (hpL : ENNReal.ofReal Tp < L ^ (2 : ℕ)) (f : 𝓜 → ℝ)
    (hf : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < L → Tp < r ^ 2 →
      ∀ s : ℝ, s < r → 𝓢.SupTendstoZero (𝓢.sliceBall x s) (𝓢.time x + Tp) f)
    {s : ℝ} (hs : ENNReal.ofReal s < L) :
    𝓢.SupTendstoZero (𝓢.sliceBall x s) (𝓢.time x + Tp) f := by
  obtain ⟨r, hr, hrL, hsr, hpr, _⟩ := exists_radius_for_two_bounds hL hs hpL hpL
  exact hf r hr hrL hpr s ((ENNReal.ofReal_lt_ofReal_iff hr).mp hsr)

end RicciFlow.Geometry.RicciFlowSpacetime
