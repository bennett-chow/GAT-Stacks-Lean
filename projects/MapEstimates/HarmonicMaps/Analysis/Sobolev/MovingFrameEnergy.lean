/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupRadialEnergy
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.Analysis.Sobolev.TangentialEnergy

/-!
# Fixed-frame energy decay from actual moving radial centers

Analytic bridge for the common-plane clause. The blowup sequence
is prescribed and is never replaced by a subsequence. Original-map energy
drops at actual moving centers, together with their convergence to a fixed
orthonormal frame, force the tangential energy of that frame to vanish.
Selecting such centers at almost every stratum point remains separate.
-/

section

open Set Metric MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi

/-- Directional energy is controlled by a frame-placement error and the
actual radial defects at two centers. Only the integration ball, rather than
the entire source, needs to be bounded. -/
theorem integral_directional_le_frame_error_add_radial
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (v b : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hball : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Ω) :
    (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖weakDifferential hu z v‖ ^ 2) ≤
      2 * ‖v - b‖ ^ 2 * (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        weakEnergyDensity hu z) +
      4 * (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖weakDifferential hu z z‖ ^ 2) +
      4 * (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖weakDifferential hu z (z - b)‖ ^ 2) := by
  let hv := fun j => (hu j).restrict isOpen_ball hball
  have hi (a : EuclideanSpace ℝ (Fin d)) :
      IntegrableOn (fun z => ‖weakDifferential hu z (z - a)‖ ^ 2) (ball 0 R) := by
    change Integrable _ (volume.restrict (ball 0 R))
    simpa only [hv, weakDifferential_restrict] using
      (memLp_weakDifferential_apply_sub hv isBounded_ball a).norm.integrable_sq
  have hi0 : IntegrableOn (fun z => ‖weakDifferential hu z z‖ ^ 2) (ball 0 R) := by
    simpa only [sub_zero] using hi 0
  have hiv := ((memLp_weakDifferential_apply hu v).mono_measure
    (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
  have hie := (integrable_weakEnergyDensity hu).mono_set hball
  have hpoint (z : EuclideanSpace ℝ (Fin d)) :
      ‖weakDifferential hu z v‖ ^ 2 ≤
        2 * ‖v - b‖ ^ 2 * weakEnergyDensity hu z +
          4 * ‖weakDifferential hu z z‖ ^ 2 +
            4 * ‖weakDifferential hu z (z - b)‖ ^ 2 := by
    let D := weakDifferential hu z
    have hsum (p q : EuclideanSpace ℝ (Fin n)) :
        ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
      nlinarith only [norm_add_sq_real p q, norm_sub_sq_real p q,
        sq_nonneg ‖p - q‖]
    have hfirst := hsum (D (v - b)) (D b)
    have hvsplit : D (v - b) + D b = D v := by rw [← map_add, sub_add_cancel]
    rw [hvsplit] at hfirst
    have hsecond : ‖D b‖ ^ 2 ≤ 2 * ‖D z‖ ^ 2 + 2 * ‖D (z - b)‖ ^ 2 := by
      have heq : D b = D z - D (z - b) := by rw [← map_sub]; congr 1; abel
      rw [heq]
      nlinarith only [norm_sub_sq_real (D z) (D (z - b)),
        norm_add_sq_real (D z) (D (z - b)), sq_nonneg ‖D z + D (z - b)‖]
    have herr := norm_weakDifferential_apply_sq_le hu z (v - b)
    change ‖D (v - b)‖ ^ 2 ≤ weakEnergyDensity hu z * ‖v - b‖ ^ 2 at herr
    change ‖D v‖ ^ 2 ≤ _
    nlinarith only [hfirst, hsecond, herr]
  calc
    _ ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        2 * ‖v - b‖ ^ 2 * weakEnergyDensity hu z +
          4 * ‖weakDifferential hu z z‖ ^ 2 +
            4 * ‖weakDifferential hu z (z - b)‖ ^ 2 := by
      exact integral_mono_ae hiv (((hie.const_mul _).add (hi0.const_mul 4)).add
        ((hi b).const_mul 4)) (Eventually.of_forall hpoint)
    _ = _ := by
      have ha := integral_add ((hie.const_mul (2 * ‖v - b‖ ^ 2)).add
        (hi0.const_mul 4)) ((hi b).const_mul 4)
      simp only [Pi.add_apply] at ha
      rw [ha, integral_add (hie.const_mul (2 * ‖v - b‖ ^ 2))
        (hi0.const_mul 4), integral_const_mul, integral_const_mul, integral_const_mul]

private theorem tendsto_moving_radial_blowup_energy_zero
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball x ρ ⊆ Ω) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hnear : ∀ᶠ i in atTop, ‖(r i)⁻¹ • (y i - x)‖ ≤ 2)
    (hdrop : Tendsto (fun i =>
      regularizedDirichletEnergy hu (y i) (2 * (R + 2) * r i) -
        regularizedDirichletEnergy hu (y i) ((R + 2) * r i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖weakDifferential (fun j => (hu j).compAddSmul x (hr i).ne') z
        (z - (r i)⁻¹ • (y i - x))‖ ^ 2) atTop (𝓝 0) := by
  let S : ℝ := R + 2
  have hS : 0 < S := by dsimp only [S]; linarith only [hR]
  let c : ℝ := 3 / (d : ℝ) * S ^ (-(d : ℝ))
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : 0 < c := mul_pos (div_pos (by norm_num) hdpos) (Real.rpow_pos_of_pos hS _)
  have hsmall : ∀ᶠ i in atTop, r i * (3 * S) ≤ ρ := by
    have ht : Tendsto (fun i => r i * (3 * S)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const (3 * S)
    exact ((tendsto_order.mp ht).2 ρ hρ).mono fun _ hi => hi.le
  have hupper : ∀ᶠ i in atTop,
      (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖weakDifferential (fun j => (hu j).compAddSmul x (hr i).ne') z
          (z - (r i)⁻¹ • (y i - x))‖ ^ 2) ≤
      (regularizedDirichletEnergy hu (y i) (2 * (R + 2) * r i) -
        regularizedDirichletEnergy hu (y i) ((R + 2) * r i)) / c := by
    filter_upwards [hnear, hsmall] with i hi hri
    let b : EuclideanSpace ℝ (Fin d) := (r i)⁻¹ • (y i - x)
    have hb : ‖b‖ ≤ 2 := hi
    have hbimage : x + r i • b = y i := by
      dsimp only [b]
      rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
      abel
    have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) (3 * S) ⊆
        (fun z => x + r i • z) ⁻¹' Ω := ball_subset_blowup_domain x hball (hr i) hri
    let hv := fun j => ((hu j).compAddSmul x (hr i).ne').restrict isOpen_ball hpull
    have hstat : IsDomainStationary hv :=
      (h.compAddSmul x (hr i).ne').restrict
        (hΩ.preimage (by fun_prop)) isOpen_ball hpull
    have houter : ball b (2 * S) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3 * S) := by
      apply ball_subset_ball'
      rw [dist_zero_right]
      dsimp only [S] at *
      linarith only [hb, hR]
    have hinner : ball b S ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3 * S) :=
      (ball_subset_ball (by linarith only [hS])).trans houter
    have hcompare : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ball b S := by
      apply ball_subset_ball'
      rw [dist_zero_left]
      dsimp only [S]
      linarith only [hb]
    have hrad := hstat.radial_energy_le_regularizedDirichletEnergy_doubling_sub
      hd measurableSet_ball isBounded_ball b hS houter
    have hscaleOuter := regularizedDirichletEnergy_restrict_compAddSmul hΩ hu x
      (hr i) isOpen_ball hpull b (mul_pos (by norm_num) hS) houter
    have hscaleInner := regularizedDirichletEnergy_restrict_compAddSmul hΩ hu x
      (hr i) isOpen_ball hpull b hS hinner
    rw [hscaleOuter, hscaleInner, hbimage] at hrad
    have hib : IntegrableOn (fun z => ‖weakDifferential hv z (z - b)‖ ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin d)) (3 * S)) := by
      change Integrable _ (volume.restrict (ball 0 (3 * S)))
      exact (memLp_weakDifferential_apply_sub hv isBounded_ball b).norm.integrable_sq
    have hmon : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖weakDifferential hv z (z - b)‖ ^ 2) ≤
        ∫ z in ball b S, ‖weakDifferential hv z (z - b)‖ ^ 2 :=
      setIntegral_mono_set
        (hib.mono_set hinner)
        (Eventually.of_forall fun z => sq_nonneg ‖weakDifferential hv z (z - b)‖)
        (Eventually.of_forall hcompare)
    have hh := (mul_le_mul_of_nonneg_left hmon hc.le).trans hrad
    have hle := (le_div_iff₀' hc).mpr hh
    simpa only [hv, weakDifferential_restrict, b, S, mul_comm] using hle
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    hupper
  simpa only [zero_div] using hdrop.div_const c

/-- A prescribed stationary blowup sequence has vanishing energy along a
fixed plane when actual moving centers approach its orthonormal frame and
the original doubled-radius energy drops at those centers vanish. The plane,
sequence and original witness are retained. No tangent pair or limiting
measure is replaced, and no geometric center-selection theorem is assumed. -/
theorem IsDomainStationary.tendsto_tangential_blowup_zero_of_moving_frame_drops
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (hball : ball x ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ}
    (e : OrthonormalBasis (Fin k) ℝ P)
    (y : ℕ → Fin k → EuclideanSpace ℝ (Fin d))
    (hframe : ∀ j, Tendsto (fun i => (r i)⁻¹ • (y i j - x)) atTop (𝓝 (e j : _)))
    {R : ℝ} (hR : 0 < R)
    (hdrop : ∀ j, Tendsto (fun i =>
      regularizedDirichletEnergy hu (y i j) (2 * (R + 2) * r i) -
        regularizedDirichletEnergy hu (y i j) ((R + 2) * r i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      weakTangentialEnergyDensity (fun j => (hu j).compAddSmul x (hr i).ne') P z)
      atTop (𝓝 0) := by
  let b (i : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin d) := (r i)⁻¹ • (y i j - x)
  let B : ℝ := R ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu x ρ
  have hsmall : ∀ᶠ i in atTop, r i * R ≤ ρ := by
    have ht : Tendsto (fun i => r i * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const R
    exact ((tendsto_order.mp ht).2 ρ hρ).mono fun _ hi => hi.le
  have hsource : ∀ᶠ i in atTop, ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      (fun z => x + r i • z) ⁻¹' Ω :=
    hsmall.mono fun i hi => ball_subset_blowup_domain x hball (hr i) hi
  have hbase := h.tendsto_radial_weakEnergy_blowup_zero hd hΩ x hρ hball hr hlim hR
  have hdir (j : Fin k) : Tendsto (fun i => ∫ z in ball
      (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖weakDifferential (fun a => (hu a).compAddSmul x (hr i).ne') z (e j : _)‖ ^ 2)
      atTop (𝓝 0) := by
    have hbn : ∀ᶠ i in atTop, ‖b i j‖ ≤ 2 := by
      have he : ‖(e j : EuclideanSpace ℝ (Fin d))‖ < 2 := by
        rw [Submodule.norm_coe, e.norm_eq_one]
        norm_num
      exact ((hframe j).norm.eventually_lt_const he).mono fun _ hi => hi.le
    have hmoving := tendsto_moving_radial_blowup_energy_zero h hd hΩ x hρ hball
      hr hlim (fun i => y i j) hR hbn (hdrop j)
    have herror : Tendsto (fun i => ‖(e j : EuclideanSpace ℝ (Fin d)) - b i j‖ ^ 2)
        atTop (𝓝 0) := by
      simpa only [b, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((tendsto_const_nhds (x := (e j : EuclideanSpace ℝ (Fin d)))).sub
          (hframe j)).norm.pow 2)
    have hupper : ∀ᶠ i in atTop,
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖weakDifferential (fun a => (hu a).compAddSmul x (hr i).ne') z (e j : _)‖ ^ 2) ≤
        2 * ‖(e j : EuclideanSpace ℝ (Fin d)) - b i j‖ ^ 2 * B +
          4 * (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ‖weakDifferential (fun a => (hu a).compAddSmul x (hr i).ne') z z‖ ^ 2) +
          4 * (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ‖weakDifferential (fun a => (hu a).compAddSmul x (hr i).ne') z
              (z - b i j)‖ ^ 2) := by
      filter_upwards [hsmall, hsource] with i hi hs
      have he := h.integral_weakEnergyDensity_blowup_le hΩ x hρ hball (hr i) hR hi
      exact (integral_directional_le_frame_error_add_radial
        (fun a => (hu a).compAddSmul x (hr i).ne') (e j : _) (b i j) hs).trans
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
            le_rfl) le_rfl)
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      hupper
    have hz := (((herror.const_mul 2).mul_const B).add (hbase.const_mul 4)).add
      (hmoving.const_mul 4)
    simpa only [zero_mul, mul_zero, add_zero] using hz
  have hsum : Tendsto (fun i => ∑ j : Fin k, ∫ z in ball
      (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖weakDifferential (fun a => (hu a).compAddSmul x (hr i).ne') z (e j : _)‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hdir j)
  have heq : (fun i => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      weakTangentialEnergyDensity (fun j => (hu j).compAddSmul x (hr i).ne') P z) =ᶠ[atTop]
      (fun i => ∑ j : Fin k, ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖weakDifferential (fun a => (hu a).compAddSmul x (hr i).ne') z (e j : _)‖ ^ 2) := by
    filter_upwards [hsource] with i hi
    simp_rw [weakTangentialEnergyDensity_eq_sum _ P e]
    rw [integral_finsetSum]
    intro j _
    exact ((memLp_weakDifferential_apply (fun a => (hu a).compAddSmul x (hr i).ne')
      (e j : _)).mono_measure (Measure.restrict_mono hi le_rfl)).norm.integrable_sq
  exact hsum.congr' heq.symm

end DeGiorgi
end

end
