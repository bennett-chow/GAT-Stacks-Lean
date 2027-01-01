/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseOverlap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.RadialTail

/-! # Actual physical radial overlap from original local Bryant profiles -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- The actual first integral, with any positive normalization, fixes the positive
physical speed. The sign is derived from original positive-radius data. -/
theorem radialSpeed_eq_original {A B : ℝ → ℝ} {C s t : ℝ} {γ : ℝ → ℝ × ℝ}
    (hC : 0 < C) (hs : 0 < s) (ha : 0 < A s) (hy : 0 < BryantProfile.phaseY A B s)
    (hγ : γ t = BryantProfile.compactPhase A B s)
    (hJ : BryantProfile.firstIntegralNumerator A B s = C * s * A s ^ 2) :
    BryantPhase.radialSpeed C γ t = Real.sqrt s * A s / BryantProfile.phaseY A B s := by
  have hr : 0 < Real.sqrt s * A s / BryantProfile.phaseY A B s :=
    div_pos (mul_pos (Real.sqrt_pos.2 hs) ha) hy
  unfold BryantPhase.radialSpeed
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hr).2
  rw [hγ]
  dsimp [BryantPhase.energy, BryantProfile.compactPhase]
  have hsq := Real.sq_sqrt hs.le
  dsimp [BryantProfile.firstIntegralNumerator] at hJ
  field_simp [ne_of_gt hC, ne_of_gt hy]
  nlinarith [hJ]

/-- The genuine inverse-clock derivative yields the ambient derivative of the
physical radius, even at phase time zero. -/
private theorem physical_radius_derivative {A B z : ℝ → ℝ} {C t : ℝ} {γ : ℝ → ℝ × ℝ}
    (hC : 0 < C) (hs : 0 < z t) (ha : 0 < A (z t))
    (hy : 0 < BryantProfile.phaseY A B (z t))
    (hγ : γ t = BryantProfile.compactPhase A B (z t))
    (hJ : BryantProfile.firstIntegralNumerator A B (z t) = C * z t * A (z t) ^ 2)
    (hz : HasDerivAt z (BryantProfile.phaseClockRate A B (z t))⁻¹ t) :
    HasDerivAt (fun u => Real.sqrt (z u)) (BryantPhase.radialSpeed C γ t) t := by
  rw [radialSpeed_eq_original hC hs ha hy hγ hJ]
  convert hz.sqrt (ne_of_gt hs) using 1
  dsimp [BryantProfile.phaseClockRate]
  have hsq := Real.sq_sqrt hs.le
  have hn : Real.sqrt (z t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp [ne_of_gt hy, ne_of_gt ha, ne_of_gt hs, hn]
  nlinarith

/-- Actual derivatives on the closed overlap and the literal anchor identify
both endpoint values of the constructed radial integral. -/
private theorem closed_physical_radius {γ : ℝ → ℝ × ℝ} {z : ℝ → ℝ} {C δ : ℝ}
    (hγ : Continuous γ) (hδ : 0 ≤ δ)
    (hz : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun u => Real.sqrt (z u)) (BryantPhase.radialSpeed C γ t) t) :
    EqOn (BryantPhase.radialCoordinate C γ (Real.sqrt (z 0)))
      (fun t => Real.sqrt (z t)) (Icc (0 : ℝ) δ) := by
  have he : Continuous (fun t => BryantPhase.energy (γ t)) :=
    continuous_const.mul ((hγ.fst.pow 2).add (hγ.snd.pow 2))
  have hq : Continuous (BryantPhase.radialSpeed C γ) :=
    ((continuous_const.sub he).div_const C).sqrt
  have h := intervalIntegral.eqOn_primitive_of_hasDerivAt ordConnected_Icc
    (show (0 : ℝ) ∈ Icc (0 : ℝ) δ from ⟨le_rfl, hδ⟩) hq.continuousOn hz
  intro t ht
  exact (h ht).symm

/-- The canonical positive-time inverse gives both actual tail values from
original profiles; no assertion about the totalized inverse at its endpoint. -/
theorem radialTail_eq_original_at_positive_time {A B : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {C L₀ r₀ s t : ℝ}
    (hγsm : ContDiff ℝ ∞ γ) (hC : 0 < C) (hL₀ : L₀ < 1)
    (hL : ∀ u ∈ Ici (0 : ℝ), BryantPhase.energy (γ u) ≤ L₀)
    (ht : 0 < t) (hs : 0 < s) (ha : 0 < A s) (hy : 0 < BryantProfile.phaseY A B s)
    (hγ : γ t = BryantProfile.compactPhase A B s)
    (hJ : BryantProfile.firstIntegralNumerator A B s = C * s * A s ^ 2) :
    BryantPhase.radialWarping C γ r₀ (BryantPhase.radialCoordinate C γ r₀ t) =
        Real.sqrt s * A s ∧
      BryantPhase.radialPotentialSlope C γ r₀ (BryantPhase.radialCoordinate C γ r₀ t) =
        2 * Real.sqrt s * deriv B s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi⟩ :=
    BryantPhase.radial_coordinate_and_inverse hγsm hC hL₀ hL r₀
  have hq := radialSpeed_eq_original hC hs ha hy hγ hJ
  have hn : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  dsimp [BryantPhase.radialWarping, BryantPhase.radialPotentialSlope]
  rw [hi t ht, hq, hγ]
  dsimp [BryantProfile.compactPhase]
  constructor
  · field_simp [ne_of_gt hy]
  · field_simp [ne_of_gt hy, ne_of_gt ha, hn]
    have hsq := Real.sq_sqrt hs.le
    dsimp [BryantProfile.phaseY, radialProfileSlope, radialSolitonMomentum]
    rw [hsq]
    ring

/-- An interior radial point has strictly interior phase time, and its recovered
squared radius is exactly the ordinary square of that radial point. -/
private theorem open_overlap_inverse {γ : ℝ → ℝ × ℝ} {z : ℝ → ℝ} {C L₀ r₀ δ r : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hC : 0 < C) (hL₀ : L₀ < 1)
    (hL : ∀ t ∈ Ici (0 : ℝ), BryantPhase.energy (γ t) ≤ L₀) (hδ : 0 ≤ δ)
    (hmatch : EqOn (BryantPhase.radialCoordinate C γ r₀)
      (fun t => Real.sqrt (z t)) (Icc (0 : ℝ) δ))
    (hz : ∀ t ∈ Icc (0 : ℝ) δ, 0 ≤ z t)
    (hr : r ∈ Ioo r₀ (BryantPhase.radialCoordinate C γ r₀ δ)) :
    BryantPhase.radialInverse C γ r₀ r ∈ Ioo (0 : ℝ) δ ∧
      z (BryantPhase.radialInverse C γ r₀ r) = r ^ 2 := by
  obtain ⟨_, _, _, _, hm, _, _, _, _, _, hi, _⟩ :=
    BryantPhase.radial_coordinate_and_inverse hγ hC hL₀ hL r₀
  obtain ⟨hp, he, _⟩ := hi r hr.1
  have hlt : BryantPhase.radialInverse C γ r₀ r < δ := by
    by_contra hn
    have hle := hm.monotoneOn hδ (Ioi_subset_Ici_self hp) (le_of_not_gt hn)
    rw [he] at hle
    exact (not_le_of_gt hr.2) hle
  have ht : BryantPhase.radialInverse C γ r₀ r ∈ Icc (0 : ℝ) δ := ⟨hp.le, hlt.le⟩
  have hsq := Real.sq_sqrt (hz _ ht)
  have hm := hmatch ht
  dsimp only at hm
  rw [← hm, he] at hsq
  exact ⟨⟨hp, hlt⟩, hsq.symm⟩

/-- On a real open radial overlap, the literal tail potential agrees with the
original squared-radius potential when anchored at an interior point. -/
private theorem anchored_potential_overlap {A : ℝ → ℝ × ℝ} {B : ℝ → ℝ}
    {C r₀ b a : ℝ} (ha : a ∈ Ioo r₀ b)
    (hV : ContinuousOn (BryantPhase.radialPotentialSlope C A r₀) (Ioo r₀ b))
    (hB : ∀ r ∈ Ioo r₀ b, HasDerivAt B (deriv B (r ^ 2)) (r ^ 2))
    (hv : ∀ r ∈ Ioo r₀ b,
      BryantPhase.radialPotentialSlope C A r₀ r = 2 * r * deriv B (r ^ 2)) :
    EqOn (BryantPhase.radialPotential C A r₀ a (B (a ^ 2)))
      (fun r => B (r ^ 2)) (Ioo r₀ b) := by
  have hd (r : ℝ) (hr : r ∈ Ioo r₀ b) :
      HasDerivAt (fun u => B (u ^ 2)) (BryantPhase.radialPotentialSlope C A r₀ r) r := by
    rw [hv r hr]
    convert (hB r hr).comp (h := fun u : ℝ => u ^ 2) r ((hasDerivAt_id r).pow 2) using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, mul_one]
      ring
  have h := intervalIntegral.eqOn_primitive_of_hasDerivAt ordConnected_Ioo ha hV hd
  intro r hr
  exact (h hr).symm

/-- One actual original smooth steady-profile witness constructs its genuine
forward radial tail and a common open physical interval on which warping and
an equally anchored potential agree with the original profiles. All inverse
claims use strictly positive phase time. Global profile gluing is subsequent. -/
theorem exists_physical_radial_overlap {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hkneg : k < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∃ (ρ δ : ℝ) (e : OpenPartialHomeomorph ℝ ℝ) (γ : ℝ → ℝ × ℝ),
      let C := -36 * k
      let r₀ := Real.sqrt (ρ / 2)
      let R := BryantPhase.radialCoordinate C γ r₀
      let S := BryantPhase.radialInverse C γ r₀
      let W := BryantPhase.radialWarping C γ r₀
      let a := R (δ / 2)
      let f := BryantPhase.radialPotential C γ r₀ a (B (a ^ 2))
      0 < ρ ∧ ρ < d ∧ 0 < δ ∧ 0 < C ∧ 0 < r₀ ∧ r₀ < a ∧ a < R δ ∧
      ContDiff ℝ ∞ γ ∧ γ 0 = compactPhase A B (ρ / 2) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (BryantPhase.field (γ t)) t ∧
        0 < (γ t).1 ∧ (γ t).1 < 1 / 2 ∧ 0 < (γ t).2 ∧
        (BryantPhase.field (γ t)).1 < 0 ∧
        BryantPhase.energy (γ t) ≤ BryantPhase.energy (γ 0) ∧
        BryantPhase.energy (γ t) < 1) ∧
      (∀ s ∈ Icc (0 : ℝ) ρ, 1 / 2 < A s ∧ 1 < phaseY A B s ∧
        firstIntegralNumerator A B s = C * s * A s ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) δ, e.symm t ∈ Ioo (0 : ℝ) ρ ∧
        γ t = compactPhase A B (e.symm t) ∧ R t = Real.sqrt (e.symm t)) ∧
      (∀ t ∈ Ioc (0 : ℝ) δ,
        W (R t) = Real.sqrt (e.symm t) * A (e.symm t) ∧
        BryantPhase.radialPotentialSlope C γ r₀ (R t) =
          2 * Real.sqrt (e.symm t) * deriv B (e.symm t)) ∧
      R '' Ici 0 = Ici r₀ ∧ R '' Ioi 0 = Ioi r₀ ∧
      ContDiffOn ℝ ∞ W (Ioi r₀) ∧ ContDiffOn ℝ ∞ f (Ioi r₀) ∧ f a = B (a ^ 2) ∧
      (∀ r ∈ Ioi r₀, 0 < W r ∧
        deriv (deriv f) r = 2 * deriv (deriv W) r / W r ∧
        1 - deriv W r ^ 2 - W r * deriv (deriv W) r + W r * deriv W r * deriv f r = 0) ∧
      (∀ r ∈ Ioo r₀ (R δ), S r ∈ Ioo (0 : ℝ) δ ∧
        r ^ 2 ∈ Ioo (0 : ℝ) ρ ∧ e.symm (S r) = r ^ 2) ∧
      EqOn W (fun r => r * A (r ^ 2)) (Ioo r₀ (R δ)) ∧
      EqOn f (fun r => B (r ^ 2)) (Ioo r₀ (R δ)) := by
  obtain ⟨ρ, δ, e, γ, hρ, hρd, hδ, hfirst, _, hm, hsrc, he0, _, hde,
      hγ0, hγsm, hγ, htarget, hmatch⟩ :=
    exists_forward_phase_overlap hd hA hB h0 hk hkneg heq
  let C := -36 * k
  let r₀ := Real.sqrt (ρ / 2)
  let R := BryantPhase.radialCoordinate C γ r₀
  let S := BryantPhase.radialInverse C γ r₀
  let W := BryantPhase.radialWarping C γ r₀
  let a := R (δ / 2)
  have hC : 0 < C := by dsimp [C]; linarith
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (by linarith)
  have hL₀ : BryantPhase.energy (γ 0) < 1 := (hγ 0 le_rfl).2.2.2.2.2.2
  have hL (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      BryantPhase.energy (γ t) ≤ BryantPhase.energy (γ 0) := by
    rw [hγ0]
    exact (hγ t ht).2.2.2.2.2.1
  have hD (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) := (hγ t ht).1
  have hY (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) := (hγ t ht).2.2.2.1
  obtain ⟨_, _, _, _, hmono, _, hclosed, hopen, _, _, hi, _⟩ :=
    BryantPhase.radial_coordinate_and_inverse hγsm hC hL₀ hL r₀
  have hR0 : R 0 = r₀ := by simp [R, BryantPhase.radialCoordinate]
  have ha : a ∈ Ioo r₀ (R δ) := by
    constructor
    · have hp := hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp)
        (show δ / 2 ∈ Ici (0 : ℝ) by change 0 ≤ δ / 2; linarith)
        (by linarith : 0 < δ / 2)
      change R 0 < R (δ / 2) at hp
      rwa [hR0] at hp
    · exact hmono (show δ / 2 ∈ Ici (0 : ℝ) by change 0 ≤ δ / 2; linarith)
        hδ.le (by linarith)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) : e.symm t ∈ Ioo (0 : ℝ) ρ :=
    hsrc (e.map_target (htarget ht))
  have hAp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) : 0 < A (e.symm t) :=
    lt_trans (by norm_num) (hfirst _ ⟨(hs t ht).1.le, (hs t ht).2.le⟩).1
  have hyp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) : 0 < phaseY A B (e.symm t) :=
    lt_trans (by norm_num) (hfirst _ ⟨(hs t ht).1.le, (hs t ht).2.le⟩).2.1
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) :
      firstIntegralNumerator A B (e.symm t) = C * e.symm t * A (e.symm t) ^ 2 :=
    (hfirst _ ⟨(hs t ht).1.le, (hs t ht).2.le⟩).2.2
  have hrd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) :=
    physical_radius_derivative hC (hs t ht).1 (hAp t ht) (hyp t ht)
      (hmatch ht) (hJ t ht) (hde t (htarget ht)).1
  have hinv0 : e.symm 0 = ρ / 2 := by simpa only [he0] using e.left_inv hm
  have hrad : EqOn R (fun t => Real.sqrt (e.symm t)) (Icc (0 : ℝ) δ) := by
    simpa only [hinv0] using closed_physical_radius hγsm.continuous hδ.le hrd
  have hvalues (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) δ) :=
    radialTail_eq_original_at_positive_time hγsm hC hL₀ hL (r₀ := r₀) ht.1
      (hs t ⟨ht.1.le, ht.2⟩).1 (hAp t ⟨ht.1.le, ht.2⟩)
      (hyp t ⟨ht.1.le, ht.2⟩) (hmatch ⟨ht.1.le, ht.2⟩) (hJ t ⟨ht.1.le, ht.2⟩)
  have hinterval (r : ℝ) (hr : r ∈ Ioo r₀ (R δ)) :=
    open_overlap_inverse hγsm hC hL₀ hL hδ.le hrad
      (fun t ht => (hs t ht).1.le) hr
  have hdomains (r : ℝ) (hr : r ∈ Ioo r₀ (R δ)) :
      S r ∈ Ioo (0 : ℝ) δ ∧ r ^ 2 ∈ Ioo (0 : ℝ) ρ ∧ e.symm (S r) = r ^ 2 := by
    have ht := (hinterval r hr).1
    have he := (hinterval r hr).2
    exact ⟨ht, he ▸ hs (S r) ⟨ht.1.le, ht.2.le⟩, he⟩
  have hwr (r : ℝ) (hr : r ∈ Ioo r₀ (R δ)) :
      W r = r * A (r ^ 2) ∧
      BryantPhase.radialPotentialSlope C γ r₀ r = 2 * r * deriv B (r ^ 2) := by
    have ht := (hdomains r hr).1
    have hv := hvalues (S r) ⟨ht.1, ht.2.le⟩
    rw [(hi r hr.1).2.1, (hdomains r hr).2.2,
      Real.sqrt_sq (hr₀.trans hr.1).le] at hv
    exact hv
  obtain ⟨hW, hV, htail⟩ := BryantPhase.radial_tail_equations hγsm hC hL₀ hL hD hY r₀
  obtain ⟨hfa, hfs, hfeq⟩ := BryantPhase.radial_potential_equations
    hγsm hC hL₀ hL hD hY (show a ∈ Ioi r₀ from ha.1) (B (a ^ 2))
  have hBd (r : ℝ) (hr : r ∈ Ioo r₀ (R δ)) :
      HasDerivAt B (deriv B (r ^ 2)) (r ^ 2) := by
    have hmem : r ^ 2 ∈ Ioo (-d) d :=
      ⟨by linarith [(hdomains r hr).2.1.1], (hdomains r hr).2.1.2.trans hρd⟩
    exact ((hB.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt (by simp)).hasDerivAt
  have hfmatch := anchored_potential_overlap ha
    (hV.continuousOn.mono (fun _ hx => hx.1)) hBd (fun r hr => (hwr r hr).2)
  refine ⟨ρ, δ, e, γ, hρ, hρd, hδ, hC, hr₀, ha.1, ha.2, hγsm, hγ0,
    ?_, hfirst, ?_, hvalues, hclosed, hopen, hW, hfs, hfa, ?_, hdomains,
    (fun r hr => (hwr r hr).1), hfmatch⟩
  · intro t ht
    exact ⟨hD t ht, (hγ t ht).2.1, (hγ t ht).2.2.1, hY t ht,
      (hγ t ht).2.2.2.2.1, hL t ht, (hγ t ht).2.2.2.2.2.2⟩
  · intro t ht
    exact ⟨hs t ht, hmatch ht, hrad ht⟩
  · intro r hr
    exact ⟨(htail r hr).1, (hfeq r hr).2⟩

end BryantProfile
