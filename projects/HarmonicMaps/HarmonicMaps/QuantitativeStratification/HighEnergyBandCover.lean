/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.HighEnergyBand
import HarmonicMaps.QuantitativeStratification.EnergyDropCover
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.EnergyScaling
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.QuantitativeStratification.SymmetryScaling

/-!
# Original-source local cover at a failed bounded query

The content constants depend only on dimension and content tolerance; all
remaining scalar choices precede the actual map and query.
An independent high-energy band supplies radial symmetry; the original source
and baseline are retained when the checked local energy-drop cover is pulled
back. This gives local E/F content, not summed tube content or global packing.

Source: Chow--Jiang--Naber, Chapter9, working book v67,
`l:annular_decomp:high_band_local_cover`.
-/
open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- A high-energy point with a genuine failed k-symmetry query has a finite
local whole-cell energy-drop cover relative to the original baseline. This
is the failed-k branch of the new bounded-Good alternative; higher symmetry
at the same query is a separate covering ball. -/
theorem exists_original_source_high_band_failed_query_cover
    (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ α > (0 : ℝ), α ≤ 1 / 32 ∧ ∃ C > (0 : ℝ),
      ∀ {Λ g hcap : ℝ}, 0 ≤ Λ → 0 < g → 0 < hcap →
      ∃ κ > (0 : ℝ), κ ≤ hcap ∧ ∃ b > (0 : ℝ), b ≤ g / 2 ∧ ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
        let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
        ∀ a ∈ ball o 1, M - κ ≤ regularizedDirichletEnergy hu a 1 →
        ∀ {k : ℕ} (y : EuclideanSpace ℝ (Fin d)), dist y a ≤ 2 →
        ∀ {q σ : ℝ}, 0 < q → 0 < σ → σ ≤ 2 → q ≤ 2 * σ →
          M - b ≤ regularizedDirichletEnergy hu y q →
          ¬ IsQuantitativelySymmetric hu k g y σ →
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball y (σ / 4) ∧
            ball y (σ / 4) ⊆ ⋃ z ∈ E ∪ F, ball z ((σ / 4) * α) ∧
            (∀ z ∈ E ∪ F, ball z (20 * ((σ / 4) * α)) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun w => regularizedDirichletEnergy hu w
              (16 * ((σ / 4) * α))) '' ball z ((σ / 4) * α)) < M - ξ) ∧
            (∑ _z ∈ E, ((σ / 4) * α) ^ k) ≤ C * (σ / 4) ^ k ∧
            (∑ _z ∈ F, ((σ / 4) * α) ^ k) < η * (σ / 4) ^ k := by
  classical
  obtain ⟨α, hα, hα32, C, hC, hparameters⟩ :=
    exists_original_baseline_energy_drop_content_cover.{0} d hd hη
  refine ⟨α, hα, hα32, C, hC, ?_⟩
  intro Λ g hcap hΛ hg hhcap
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (10 : ℝ) ^ (2 - (d : ℝ)) * Λ
  have hΛloc : 0 ≤ Λloc := by positivity
  obtain ⟨δ, hδ, ξ, hξ, hcover⟩ := hparameters hΛloc hg
  let Crad := radialSymmetryConstant d
  have hCrad : 0 < Crad := radialSymmetryConstant_pos hd
  let ω := min δ (Crad * ξ)
  have hω : 0 < ω := lt_min hδ (mul_pos hCrad hξ)
  have hωδ : ω ≤ δ := min_le_left _ _
  have hωξ : ω ≤ Crad * ξ := min_le_right _ _
  let e := ω / (4 * Crad)
  have he : 0 < e := div_pos hω (by positivity)
  have heq : 4 * Crad * e = ω := by
    dsimp only [e]
    field_simp [hCrad.ne']
  have heξ : e ≤ ξ / 4 := by nlinarith only [hωξ, heq, hCrad]
  obtain ⟨κ, hκ, hκcap, _b₀, _hb₀, _hb₀g, hband_parameters⟩ :=
    exists_original_baseline_high_energy_band_radial_parameters d hd hΛ hω hg hhcap
  let b := min (g / 2) e
  have hb : 0 < b := lt_min (half_pos hg) he
  have hbg : b ≤ g / 2 := min_le_left _ _
  have hbe : b ≤ e := min_le_right _ _
  refine ⟨κ, hκ, hκcap, b, hb, hbg,
    ξ / 2, half_pos hξ, ?_⟩
  intro n o u hu hstat henergy
  dsimp only
  let M := sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1)
  intro a ha hanchor k y hya q σ hq hσ hσ2 hqσ hband hnot
  have hupper := (hband_parameters n u o hu hstat henergy a ha hanchor).1
  change ∀ x, dist x a ≤ 5 / 2 → regularizedDirichletEnergy hu x 12 ≤ M + e at hupper
  let s := σ / 4
  have hs : 0 < s := div_pos hσ (by norm_num)
  have hs2 : s ≤ 1 / 2 := by dsimp only [s]; linarith only [hσ2]
  have hσeq : 4 * s = σ := by dsimp only [s]; ring
  have hq10 : q ≤ 10 * s := by
    have hq8 : q ≤ 8 * s := by rw [← hσeq] at hqσ; linarith only [hqσ]
    linarith only [hq8, hs]
  have hball12 (z : EuclideanSpace ℝ (Fin d)) (hza : dist z a ≤ 5 / 2) :
      ball z 12 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hao : dist a o < 1 := ha
    have hzo := dist_triangle z a o
    linarith only [hza, hao, hzo]
  have hy12 : ball y 12 ⊆ ball o 20 :=
    hball12 y (by linarith only [hya])
  have h20 : 2 * (10 * s) ≤ (12 : ℝ) := by linarith only [hs2]
  have hup20 : regularizedDirichletEnergy hu y (2 * (10 * s)) ≤ M + e :=
    (hstat.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
      y hy12 ⟨by positivity, h20⟩ ⟨by norm_num, le_rfl⟩ h20).trans
      (hupper y (by linarith only [hya]))
  have hrad := hstat.radial_average_le_of_regularized_energy_band hd
    measurableSet_ball isBounded_ball y hq hq10
    ((ball_subset_ball h20).trans hy12) hup20 hband
  have hrad_budget : Crad * (e + b) < δ := by
    have hb' := mul_le_mul_of_nonneg_left hbe hCrad.le
    nlinarith only [hb', heq, hωδ, hω]
  have hradial : IsQuantitativelySymmetric hu 0 δ y (10 * s) := by
    apply (isQuantitativelySymmetric_zero_iff hu δ y (10 * s)).mpr
    refine ⟨by positivity, (ball_subset_ball ?_).trans hy12, ?_⟩
    · linarith only [hs2]
    · exact hrad.trans_lt hrad_budget
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => y + s • z
  have hy10 : ball y 10 ⊆ ball o 20 := (ball_subset_ball (by norm_num)).trans hy12
  have hs20 : s * 20 ≤ (10 : ℝ) := by linarith only [hs2]
  have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 20 ⊆ T ⁻¹' ball o 20 :=
    ball_subset_blowup_domain y hy10 hs hs20
  let hv (j : Fin n) := ((hu j).compAddSmul y hs.ne').restrict isOpen_ball hpull
  have hstatv : IsDomainStationary hv :=
    (hstat.compAddSmul y hs.ne').restrict (measurableSet_ball.preimage (by fun_prop))
      isOpen_ball hpull
  have hint : (∫ z in ball y 10, weakEnergyDensity hu z) ≤ Λ :=
    (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Filter.Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Filter.Eventually.of_forall hy10)).trans henergy
  have houter : scaledDirichletEnergy hu y 10 ≤ (10 : ℝ) ^ (2 - (d : ℝ)) * Λ := by
    exact mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (by norm_num) _)
  have henergyv : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
      weakEnergyDensity hv z) ≤ Λloc := by
    have hblow := hstat.integral_weakEnergyDensity_blowup_le measurableSet_ball y
      (by norm_num : (0 : ℝ) < 10) hy10 hs (by norm_num : (0 : ℝ) < 20) hs20
    exact hblow.trans (by
      simpa only [Λloc, mul_assoc] using
        mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _))
  have hscore (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
      weakSymmetryEnergy hv P 0 r = weakSymmetryEnergy hu P y (s * r) := by
    rw [weakSymmetryEnergy_restrict]
    simpa only [smul_zero, add_zero] using weakSymmetryEnergy_compAddSmul hu P y 0 hs r
  have hradialv : IsQuantitativelySymmetric hv 0 δ 0 10 := by
    obtain ⟨_, _, P, hP, hscoreP⟩ := hradial
    refine ⟨by norm_num, ball_subset_ball (by norm_num), P, hP, ?_⟩
    rw [hscore]
    simpa only [mul_comm] using hscoreP
  have hnotv : ¬ IsQuantitativelySymmetric hv k g 0 4 := by
    rintro ⟨_, _, P, hP, hscoreP⟩
    apply hnot
    refine ⟨hσ, (ball_subset_ball ?_).trans hy12, P, hP, ?_⟩
    · linarith only [hσ2]
    · rw [hscore] at hscoreP
      simpa only [mul_comm, hσeq] using hscoreP
  have hpre (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
      T ⁻¹' ball (T z) (s * r) = ball z r :=
    Metric.preimage_add_smul_ball y z hs r
  have hmem (z w : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
      T z ∈ ball (T w) (s * r) ↔ z ∈ ball w r := by
    change z ∈ T ⁻¹' ball (T w) (s * r) ↔ z ∈ ball w r
    rw [hpre]
  have heq (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
      (hquery : ball z r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20) :
      regularizedDirichletEnergy hv z r = regularizedDirichletEnergy hu (T z) (s * r) := by
    exact regularizedDirichletEnergy_restrict_compAddSmul measurableSet_ball hu y hs
      isOpen_ball hpull z hr hquery
  let Mloc := sSup ((fun z => regularizedDirichletEnergy hv z 16) '' ball 0 1)
  have hMloc : Mloc ≤ M + e := by
    apply csSup_le ((nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1)).image _)
    rintro t ⟨z, hz, rfl⟩
    have hz0 : dist z 0 < 1 := hz
    have hquery : ball z 16 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20 := by
      apply ball_subset_ball'
      linarith only [hz0]
    change regularizedDirichletEnergy hv z 16 ≤ M + e
    rw [heq z (by norm_num) hquery]
    have hzy : T z ∈ ball y s := by
      have hh := (hmem z 0 1).mpr hz
      simpa only [T, smul_zero, add_zero, mul_one] using hh
    have hza : dist (T z) a ≤ 5 / 2 := by
      have hzy' : dist (T z) y < s := hzy
      have ht := dist_triangle (T z) y a
      linarith only [ht, hzy', hya, hs2]
    have h16s : s * 16 ≤ (12 : ℝ) := by linarith only [hs2]
    exact (hstat.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
      (T z) (hball12 (T z) hza) ⟨by positivity, h16s⟩
      ⟨by norm_num, le_rfl⟩ h16s).trans (hupper (T z) hza)
  obtain ⟨E, F, hdisj, hcenters, hcoverv, hsource, hgap, hE, hF, _hmarkers⟩ :=
    hcover (0 : EuclideanSpace ℝ (Fin d)) hv hstatv henergyv hradialv hnotv
  have hTinj : Function.Injective T := by
    intro z w hzw
    exact (smul_right_injective _ hs.ne') (add_left_cancel hzw)
  have hTinverse (z : EuclideanSpace ℝ (Fin d)) : T (s⁻¹ • (z - y)) = z := by
    simp only [T, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hmapmem {z : EuclideanSpace ℝ (Fin d)} :
      z ∈ E.image T ∪ F.image T ↔ ∃ w ∈ E ∪ F, T w = z := by
    rw [← Finset.image_union]
    exact Finset.mem_image
  refine ⟨E.image T, F.image T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hzE hzF
    obtain ⟨v, hvE, hvz⟩ := Finset.mem_image.mp hzE
    obtain ⟨w, hwF, hwz⟩ := Finset.mem_image.mp hzF
    have hvw : v = w := hTinj (hvz.trans hwz.symm)
    exact Finset.disjoint_left.mp hdisj hvE (hvw.symm ▸ hwF)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hmapmem.mp hz
    have hh := (hmem w 0 1).mpr (hcenters hw)
    simpa only [T, smul_zero, add_zero, mul_one] using hh
  · intro z hz
    let w := s⁻¹ • (z - y)
    have hwT : T w = z := hTinverse z
    have hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      apply (hmem w 0 1).mp
      simpa only [hwT, T, smul_zero, add_zero, mul_one] using hz
    obtain ⟨v, hvEF, hwv⟩ := mem_iUnion₂.mp (hcoverv hw)
    apply mem_iUnion₂.mpr
    refine ⟨T v, hmapmem.mpr ⟨v, hvEF, rfl⟩, ?_⟩
    simpa only [hwT] using (hmem w v α).mpr hwv
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hmapmem.mp hz
    intro v hv
    let t := s⁻¹ • (v - y)
    have htT : T t = v := hTinverse v
    have htw : t ∈ ball w (20 * α) := by
      apply (hmem t w (20 * α)).mp
      rw [htT, show s * (20 * α) = 20 * (s * α) by ring]
      exact hv
    have hh := hpull (hsource w hw htw)
    simpa only [mem_preimage, htT] using hh
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hsourcew := hsource w (Finset.mem_union_left F hw)
    have hqueries (v : EuclideanSpace ℝ (Fin d)) (hv : v ∈ ball w α) :
        ball v (16 * α) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20 := by
      apply Set.Subset.trans ?_ hsourcew
      apply ball_subset_ball'
      have hvw : dist v w < α := hv
      linarith only [hvw, hα]
    have hsup := sSup_regularizedDirichletEnergy_restrict_compAddSmul
      measurableSet_ball hu y hs isOpen_ball hpull w α
      (mul_pos (by norm_num) hα) hqueries
    have hgapw := hgap w hw
    change sSup ((fun v => regularizedDirichletEnergy hv v (16 * α)) '' ball w α) <
      Mloc - ξ at hgapw
    rw [hsup] at hgapw
    have hgapw' : sSup ((fun v => regularizedDirichletEnergy hu v (16 * (s * α))) ''
        ball (T w) (s * α)) < Mloc - ξ := by
      simpa only [T, mul_assoc, mul_comm, mul_left_comm] using hgapw
    linarith only [hgapw', hMloc, heξ, hξ]
  · rw [Finset.sum_image (fun _ _ _ _ hzw => hTinj hzw)]
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    calc
      s ^ k * (∑ _z ∈ E, α ^ k) ≤ s ^ k * C :=
        mul_le_mul_of_nonneg_left hE (pow_nonneg hs.le k)
      _ = C * s ^ k := mul_comm _ _
  · rw [Finset.sum_image (fun _ _ _ _ hzw => hTinj hzw)]
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    calc
      s ^ k * (∑ _z ∈ F, α ^ k) < s ^ k * η :=
        mul_lt_mul_of_pos_left hF (pow_pos hs k)
      _ = η * s ^ k := mul_comm _ _

end DeGiorgi
end
