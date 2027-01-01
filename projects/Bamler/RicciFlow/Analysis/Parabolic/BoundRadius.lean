/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.CompactFiberBound
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Extended parabolic bound radius on an exact time domain

Fixed spatial worldlines, open reference-time balls and closed intersected time
windows. The distance input may be extended. Time endpoints use within-domain
continuity and order-connectedness, with no time extension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic

/-- Admissibility on fixed spatial worldlines and the exact intersected two-sided time window. -/
def IsParabolicBoundRadius {X : Type*} (d : ℝ → X → X → ℝ≥0∞)
    (F : ℝ → X → ℝ) (I : Set ℝ) (x : X) (t r : ℝ) : Prop :=
  0 < r ∧ ∀ s ∈ I, |s-t| ≤ r^2 → ∀ y, d t x y < ENNReal.ofReal r → F s y ≤ r⁻¹^2

/-- Extended supremum of the positive admissible radii. -/
def parabolicBoundRadius {X : Type*} (d : ℝ → X → X → ℝ≥0∞)
    (F : ℝ → X → ℝ) (I : Set ℝ) (x : X) (t : ℝ) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : IsParabolicBoundRadius d F I x t r, ENNReal.ofReal r

variable {X : Type*} {d : ℝ → X → X → ℝ≥0∞} {F : ℝ → X → ℝ}
  {I : Set ℝ} {x : X} {t r ρ : ℝ}

/-- Admissibility is downward closed among positive radii. -/
theorem IsParabolicBoundRadius.mono (hr : IsParabolicBoundRadius d F I x t r)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) : IsParabolicBoundRadius d F I x t ρ := by
  refine ⟨hρ,?_⟩
  intro s hs hst y hy
  have hsq : ρ^2 ≤ r^2 := sq_le_sq₀ hρ.le hr.1.le |>.mpr hρr
  have hi : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hρr
  exact (hr.2 s hs (hst.trans hsq) y (hy.trans_le (ENNReal.ofReal_le_ofReal hρr))).trans
    ((sq_le_sq₀ (inv_nonneg.mpr hr.1.le) (inv_nonneg.mpr hρ.le)).mpr hi)

/-- Each actual admissible radius is below the extended supremum. -/
theorem IsParabolicBoundRadius.le_radius (hr : IsParabolicBoundRadius d F I x t r) :
    ENNReal.ofReal r ≤ parabolicBoundRadius d F I x t := by
  exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)

/-- Every smaller positive radius is admissible, including when the supremum is infinite. -/
theorem isParabolicBoundRadius_of_lt (hr : 0 < r)
    (hbound : ENNReal.ofReal r < parabolicBoundRadius d F I x t) :
    IsParabolicBoundRadius d F I x t r := by
  obtain ⟨ρ,hρ⟩ := lt_iSup_iff.mp hbound
  obtain ⟨hρ,hlt⟩ := lt_iSup_iff.mp hρ
  exact hρ.mono hr (ENNReal.ofReal_lt_ofReal_iff hρ.1 |>.mp hlt).le

/-- A positive admissible radius proves the true extended radius is positive. -/
theorem IsParabolicBoundRadius.radius_pos (hr : IsParabolicBoundRadius d F I x t r) :
    0 < parabolicBoundRadius d F I x t :=
  (ENNReal.ofReal_pos.mpr hr.1).trans_le hr.le_radius

/-- Infinite radius is exactly admissibility of every positive radius. -/
theorem parabolicBoundRadius_eq_top_iff : parabolicBoundRadius d F I x t = ⊤ ↔
    ∀ r > 0, IsParabolicBoundRadius d F I x t r := by
  constructor
  · intro h r hr
    apply isParabolicBoundRadius_of_lt hr
    rw [h]
    exact ENNReal.ofReal_lt_top
  · intro h
    by_contra hf
    let R := (parabolicBoundRadius d F I x t).toReal + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hle := (h R hR).le_radius
    have hlt : parabolicBoundRadius d F I x t < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal hf]
      apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
      dsimp [R]
      linarith
    exact (not_lt_of_ge hle) hlt

/-- Positive curvature at the reference point forces a finite radius. -/
theorem parabolicBoundRadius_ne_top_of_pos {X : Type*}
    {d : ℝ → X → X → ℝ≥0∞} {F : ℝ → X → ℝ} {I : Set ℝ}
    {x : X} {t : ℝ} (ht : t ∈ I) (hd : d t x x = 0) (hF : 0 < F t x) :
    parabolicBoundRadius d F I x t ≠ ⊤ := by
  intro htop
  let r := 1 + (F t x)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hri : r⁻¹ < F t x := by
    have h := (inv_lt_inv₀ hr (inv_pos.mpr hF)).mpr (by dsimp [r]; linarith)
    simpa only [inv_inv] using h
  have hr1 : r⁻¹ ≤ 1 := (inv_le_one₀ hr).mpr (by dsimp [r]; linarith [inv_pos.mpr hF])
  have hbound := (parabolicBoundRadius_eq_top_iff.mp htop r hr).2 t ht
    (by simpa only [sub_self,abs_zero] using sq_nonneg r) x
    (by rw [hd]; exact ENNReal.ofReal_pos.mpr hr)
  have hnonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  nlinarith

end DifferentialGeometry.Analysis.Parabolic


namespace DifferentialGeometry.Analysis.Parabolic

/-- Uniform positive admissibility on compact time sets, using the actual joint curvature field. -/
theorem exists_uniform_parabolicBoundRadius {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {d : ℝ → M → M → ℝ≥0∞} {I K : Set ℝ} {F : ℝ → M → ℝ}
    (hF : ContinuousOn (fun z : ℝ × M => F z.1 z.2) (I ×ˢ univ))
    (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ r > 0, ∀ t ∈ K, ∀ x, IsParabolicBoundRadius d F I x t r := by
  obtain ⟨δ,hδ,C,hC⟩ := hF.exists_uniform_bound_near_compact_times hK hKI
  let r := min (min δ 1) (|C|+1)⁻¹
  have hCp : 0 < |C|+1 := by positivity
  have hr : 0 < r := lt_min (lt_min hδ zero_lt_one) (inv_pos.mpr hCp)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hri : r ≤ (|C|+1)⁻¹ := min_le_right _ _
  have hinv : |C|+1 ≤ r⁻¹ := (le_inv_comm₀ hr hCp).mp hri
  have hinv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  refine ⟨r,hr,fun t ht x => ⟨hr,?_⟩⟩
  intro s hs hst y _
  have hsq : r^2 ≤ δ := (by nlinarith : r^2 ≤ r).trans hrδ
  have hcy := hC t ht s hs (hst.trans hsq) y
  have hCa := le_abs_self C
  nlinarith [sq_nonneg (r⁻¹-1)]

/-- Positivity at every time of the exact domain. -/
theorem parabolicBoundRadius_pos_of_continuous {M : Type*}
    [TopologicalSpace M] [CompactSpace M] {d : ℝ → M → M → ℝ≥0∞}
    {F : ℝ → M → ℝ} {I : Set ℝ} {t : ℝ}
    (hF : ContinuousOn (fun z : ℝ × M => F z.1 z.2) (I ×ˢ univ))
    (ht : t ∈ I) (x : M) : 0 < parabolicBoundRadius d F I x t := by
  obtain ⟨r,_,hr⟩ := exists_uniform_parabolicBoundRadius (d := d) hF
    (isCompact_singleton (x := t)) (singleton_subset_iff.mpr ht)
  exact (hr t (mem_singleton t) x).radius_pos


/-- Admissibility is closed at a positive finite limiting radius. The contracted times
remain in the original interval, including at its endpoints. -/
theorem isParabolicBoundRadius_of_forall_lt {X : Type*}
    {d : ℝ → X → X → ℝ≥0∞} {F : ℝ → X → ℝ} {I : Set ℝ}
    {x : X} {t r : ℝ} (hI : I.OrdConnected) (ht : t ∈ I) (hr : 0 < r)
    (hF : ∀ y, ContinuousOn (fun s => F s y) I)
    (hsmall : ∀ ρ, 0 < ρ → ρ < r → IsParabolicBoundRadius d F I x t ρ) :
    IsParabolicBoundRadius d F I x t r := by
  refine ⟨hr,?_⟩
  intro s hs hst y hy
  let T : ℝ → ℝ := fun ρ => t + (ρ^2 / r^2)*(s-t)
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hT : Tendsto T (𝓝[<] r) (𝓝 s) := by
    have hc : Continuous T := by dsimp [T]; fun_prop
    have he : T r = s := by simp [T,div_self hr2.ne']
    simpa [he] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] r ≤ 𝓝 r)
  have hmem : ∀ᶠ ρ in 𝓝[<] r, T ρ ∈ I := by
    filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ
    have hc : ρ^2/r^2 ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (sq_nonneg _) hr2.le, (div_le_one hr2).mpr ?_⟩
      exact (sq_le_sq₀ hρ.1.le hr.le).mpr hρ.2.le
    exact hI.convex.add_smul_sub_mem ht hs hc
  have hFT : Tendsto (fun ρ => F (T ρ) y) (𝓝[<] r) (𝓝 (F s y)) :=
    (hF y s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hT,hmem⟩)
  have hinv : Tendsto (fun ρ : ℝ => ρ⁻¹^2) (𝓝[<] r) (𝓝 (r⁻¹^2)) :=
    ((continuousAt_id.inv₀ hr.ne').pow 2).tendsto.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ ρ in 𝓝[<] r, d t x y < ENNReal.ofReal ρ :=
    tendsto_const_nhds.eventually_lt
      (ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hy
  apply le_of_tendsto_of_tendsto hFT hinv
  filter_upwards [Ioo_mem_nhdsLT hr,hmem,hball] with ρ hρ hTρ hyρ
  have htime : |T ρ-t| ≤ ρ^2 := by
    calc
      |T ρ-t| = (ρ^2/r^2)*|s-t| := by
        simp only [T,add_sub_cancel_left,abs_mul,
          abs_of_nonneg (div_nonneg (sq_nonneg ρ) hr2.le)]
      _ ≤ (ρ^2/r^2)*r^2 := mul_le_mul_of_nonneg_left hst
        (div_nonneg (sq_nonneg ρ) hr2.le)
      _ = ρ^2 := div_mul_cancel₀ _ hr2.ne'
  exact (hsmall ρ hρ.1 hρ.2).2 (T ρ) hTρ htime y hyρ

/-- The actual positive finite supremum is admissible; no future-time extension is used. -/
theorem isParabolicBoundRadius_toReal {X : Type*}
    {d : ℝ → X → X → ℝ≥0∞} {F : ℝ → X → ℝ} {I : Set ℝ}
    {x : X} {t : ℝ} (hI : I.OrdConnected) (ht : t ∈ I)
    (hF : ∀ y, ContinuousOn (fun s => F s y) I)
    (hp : 0 < parabolicBoundRadius d F I x t)
    (hf : parabolicBoundRadius d F I x t ≠ ⊤) :
    IsParabolicBoundRadius d F I x t (parabolicBoundRadius d F I x t).toReal := by
  have hr : 0 < (parabolicBoundRadius d F I x t).toReal :=
    ENNReal.toReal_pos hp.ne' hf
  apply isParabolicBoundRadius_of_forall_lt hI ht hr hF
  intro ρ hρ hρr
  apply isParabolicBoundRadius_of_lt hρ
  rw [← ENNReal.ofReal_toReal hf]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hρr

end DifferentialGeometry.Analysis.Parabolic
