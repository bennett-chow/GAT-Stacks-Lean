/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.DimensionReduction
import HarmonicMaps.Geometry.AffinePlaneComparison
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Topology.MetricSpace.ClosedVariableTube

/-!
# Nearest-carrier application of the actual original-source off-plane theorem

Use original-source off-plane dimension reduction and clipped-carrier normal
separation. This does not construct
a carrier or assume localization. Its inputs are the actual assigned plane's
score and bilateral clipped comparison, together with a genuine nearest point.
The final assigned annular producer supplies that score/comparison package;
nearest-point existence and the cutoff-to-query inequality are subsequent steps.
-/

open Set Metric MeasureTheory Filter
noncomputable section
namespace DeGiorgi

private theorem near_carrier_normal_separation
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} {t α : ℝ}
    (Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hy : y ∈ K) (ht : 0 < t) (hxy : dist x y = t)
    (hnearest : infDist x K = t) (hα : 0 ≤ α) (hαcap : α ≤ 1 / 1000)
    (hH : hausdorffEDist (K ∩ ball y (200 * t))
      ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y (200 * t)) ≤
        ENNReal.ofReal (α * (200 * t))) :
    t / 2 ≤ ‖Q.directionᗮ.starProjection (x - y)‖ := by
  have hq : 0 < 200 * t := by positivity
  have hη : 0 ≤ α * (200 * t) := by positivity
  have hηsmall : α * (200 * t) ≤ t / 5 := by
    calc
      α * (200 * t) ≤ (1 / 1000 : ℝ) * (200 * t) :=
        mul_le_mul_of_nonneg_right hαcap hq.le
      _ = t / 5 := by ring
  have hmargin : dist x y + α * (200 * t) < 200 * t := by
    rw [hxy]
    linarith only [hηsmall, ht]
  have hKclip : (K ∩ ball y (200 * t)).Nonempty := ⟨y, hy, mem_ball_self hq⟩
  have hfinite : hausdorffEDist (K ∩ ball y (200 * t))
      ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y (200 * t)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH
  have hQclip : ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y (200 * t)).Nonempty :=
    nonempty_of_hausdorffEDist_ne_top hKclip hfinite
  let : Nonempty Q := ⟨⟨hQclip.choose, hQclip.choose_spec.1⟩⟩
  have hn := Q.infDist_carrier_sub_le_normal_of_clipped_hausdorffEDist_le
    hy hq hη hH hmargin
  rw [hnearest] at hn
  linarith only [hn, hηsmall, ht]

/-- At a sufficiently near point outside a carrier, its assigned plane at the
literal radius 200 times the nearest distance yields higher symmetry on a
controlled original-source scale. All constants precede the carrier and map. -/
theorem exists_near_carrier_higher_symmetry_parameters
    (d : ℕ) (hd : 0 < d) (Λ ε : ℝ) (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ 1 / 8 ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        ∀ (K : Set (EuclideanSpace ℝ (Fin d)))
          (x y : EuclideanSpace ℝ (Fin d)) (t α : ℝ),
          y ∈ K ∩ ball o 2 → 0 < t → t ≤ 1 / 400 →
          dist x y = t → infDist x K = t → 0 ≤ α → α ≤ 1 / 1000 →
          ∀ (Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
            weakSymmetryEnergy hu Q.direction y (200 * t) < δ →
            hausdorffEDist (K ∩ ball y (200 * t))
              ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y (200 * t)) ≤
                ENNReal.ofReal (α * (200 * t)) →
            ∃ s ∈ Icc (100 * σ * t) (1 / 32), ball x s ⊆ ball o 20 ∧
              IsQuantitativelySymmetric hu (Module.finrank ℝ Q.direction + 1) ε x s := by
  obtain ⟨σ, hσ, δ, hδ, hσmax, hparameters⟩ :=
    exists_original_source_off_plane_symmetry_scale d hd Λ
      (1 / 4000) ε (1 / 8) (by norm_num) hε (by norm_num) (by norm_num)
  refine ⟨σ, hσ, δ, hδ, hσmax, ?_⟩
  intro n o u hu hstat henergy K x y t α hy ht htcap hxy hnearest hα hαcap Q hscore hH
  have hnormal : t / 2 ≤ ‖Q.directionᗮ.starProjection (x - y)‖ :=
    near_carrier_normal_separation Q hy.1 ht hxy hnearest hα hαcap hH
  have hR : 0 < 100 * t := by positivity
  have hR4 : 100 * t ≤ (4 : ℝ) := by linarith only [htcap]
  have hx : x ∈ ball y (100 * t) := by
    rw [mem_ball, hxy]
    linarith only [ht]
  have hscore' : weakSymmetryEnergy hu Q.direction y (2 * (100 * t)) < δ := by
    simpa only [show 2 * (100 * t) = 200 * t by ring] using hscore
  have hsep : (1 / 4000 : ℝ) * (100 * t) ≤
      ‖Q.directionᗮ.starProjection (x - y)‖ := by
    linarith only [hnormal, ht]
  obtain ⟨s, hs, hball, hrank, hgain⟩ :=
    hparameters o hu hstat henergy y hy.2 hR hR4 Q.direction x hx hscore' hsep
  have hspos : 0 < s := (mul_pos hσ hR).trans_le hs.1
  have hslow : 100 * σ * t ≤ s := by nlinarith only [hs.1]
  have hshigh : s ≤ (1 / 32 : ℝ) := by nlinarith only [hs.2, htcap]
  exact ⟨s, ⟨hslow, hshigh⟩, hball, hspos, hball,
    Q.direction ⊔ Submodule.span ℝ
      ({Q.directionᗮ.starProjection (x - y)} : Set (EuclideanSpace ℝ (Fin d))),
    hrank, hgain⟩

end DeGiorgi
end

/-!
# Same-family higher symmetry outside the raw annular tube

The original-source off-plane estimate, actual nearest query and coarse-seed
comparison give two compatible scale windows. This is a bounded application,
not a second family construction.
Source: Chapter9, c:annular_decomp:original_raw_localization, working V114.
-/

open Set Metric MeasureTheory
open scoped NNReal
noncomputable section
namespace DeGiorgi

/-- Uniform higher symmetry outside the raw tube of the SAME actual fourfold
limit image. The assigned-plane assumptions are the original map's score and
bilateral approximation on the same query ball. Neither a nearest point nor
higher symmetry is assumed. All analytic choices precede the map and family. -/
theorem exists_same_family_annular_complement_symmetry_parameters
    (d : ℕ) (hd : 0 < d) (Λ ε : ℝ) (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ 1 / 8 ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        ∀ {k : ℕ} {cN : EuclideanSpace ℝ (Fin d) → ℝ}
          {M₁ M₂ Δ : ℝ≥0}
          {L : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
          (hF : IsReifenbergSubspaceFamily k Δ cN L)
          (D : Reifenberg.CutoffData cN M₁ M₂),
          Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
          ∀ (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            Module.finrank ℝ P₀ = k →
            (∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P₀.toAffineSubspace) →
            ∀ a ∈ ball o 1,
              weakSymmetryEnergy hu P₀ a 8 < δ →
              let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
              let T := K ∩ ball o 2
              ∀ (c : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
                (∀ y ∈ K ∩ ball a 4, 0 ≤ c y ∧ c y ≤ b) →
                (∀ y ∈ K ∩ ball a 4, ∀ q : ℝ, 0 < q → c y < q → q ≤ 4 →
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Module.finrank ℝ Q.direction = k ∧
                    weakSymmetryEnergy hu Q.direction y q < δ ∧
                    hausdorffEDist (K ∩ ball y q)
                      ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y q) ≤
                        ENNReal.ofReal (q / 1000)) →
                ∀ x ∈ ball o 1,
                  x ∉ ⋃ y ∈ T, closedBall y (min (c y) b / 100) →
                  ∃ s, 0 < s ∧ σ * infDist x T ≤ s ∧ s ≤ 1 / 2 ∧
                    ball x s ⊆ ball o 20 ∧
                    IsQuantitativelySymmetric hu (k + 1) ε x s := by
  obtain ⟨σn, hσn, δn, hδn, hσnmax, hnearParameters⟩ :=
    exists_near_carrier_higher_symmetry_parameters d hd Λ ε hε
  obtain ⟨σf, hσf, δf, hδf, _hσfmax, hfarParameters⟩ :=
    exists_original_source_off_plane_symmetry_scale d hd Λ (1 / 4000) ε (1 / 8)
      (by norm_num) hε (by norm_num) (by norm_num)
  have hσ : 0 < min σn σf := lt_min hσn hσf
  refine ⟨min σn σf, hσ, min δn δf, lt_min hδn hδf,
    (min_le_left σn σf).trans hσnmax, ?_⟩
  intro n o u hu hstat henergy k cN M₁ M₂ Δ L hF D hsmall P₀ hP₀ hcoarse a ha hscore
  dsimp only
  intro c b hcutoff hfine x hx hout
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    range (fun p => a + (4 : ℝ) • D.limitMap hF p)
  let T : Set (EuclideanSpace ℝ (Fin d)) := K ∩ ball o 2
  have hclosedMap : IsClosedMap (fun p => a + (4 : ℝ) • D.limitMap hF p) :=
    ((isClosedMap_add_left a).comp
      (isClosedMap_smul_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0))).comp
      (D.limitMap_isClosedEmbedding hF hsmall).isClosedMap
  have hK : IsClosed K := hclosedMap.isClosed_range
  obtain ⟨p, _hpzero, hpT, _hpa, hdistT⟩ :=
    D.exists_zero_seed_fourfold_limit_point_in_original_two_ball
      hF hsmall P₀ hcoarse o a ha
  have hKne : K.Nonempty := ⟨a + (4 : ℝ) • D.limitMap hF p, hpT.1⟩
  by_cases hnear : infDist x K ≤ 1 / 400
  · obtain ⟨y, hyT, hya, hxy, ht, htruncated, hcy, hq, hqhalf, _hqball, _hmargin⟩ :=
      Metric.exists_nearest_query_of_notMem_capped_raw_tube
        hK hKne ha hx hcutoff hout hnear
    obtain ⟨Q, hQrank, hQscore, hQclip⟩ :=
      hfine y ⟨hyT.1, hya⟩ (200 * infDist x K) hq
        (by linarith only [hcy, ht]) (by linarith only [hqhalf])
    have hQscore' : weakSymmetryEnergy hu Q.direction y (200 * infDist x K) < δn :=
      hQscore.trans_le (min_le_left δn δf)
    have hQclip' : hausdorffEDist (K ∩ ball y (200 * infDist x K))
        ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball y (200 * infDist x K)) ≤
          ENNReal.ofReal ((1 / 1000 : ℝ) * (200 * infDist x K)) := by
      rw [show (200 * infDist x K) / 1000 =
        (1 / 1000 : ℝ) * (200 * infDist x K) by ring] at hQclip
      exact hQclip
    obtain ⟨s, hs, hball, hsym⟩ :=
      hnearParameters o hu hstat henergy K x y (infDist x K) (1 / 1000)
        hyT ht hnear hxy rfl (by norm_num) le_rfl Q hQscore' hQclip'
    have hslow : min σn σf * infDist x T ≤ s := by
      change min σn σf * infDist x (K ∩ ball o 2) ≤ s
      rw [htruncated]
      calc
        min σn σf * infDist x K ≤ σn * infDist x K :=
          mul_le_mul_of_nonneg_right (min_le_left σn σf) ht.le
        _ ≤ 100 * σn * infDist x K := by nlinarith only [mul_pos hσn ht]
        _ ≤ s := hs.1
    rw [hQrank] at hsym
    exact ⟨s, hsym.1, hslow, hs.2.trans (by norm_num), hball, hsym⟩
  · have hfar : (1 / 400 : ℝ) < infDist x K := lt_of_not_ge hnear
    have hnormal := D.one_div_eight_hundred_lt_normal_of_far_fourfold_limitMap
      hF hsmall P₀ hcoarse a x hfar
    have ha2 : a ∈ ball o 2 := (show dist a o < 1 from ha).trans (by norm_num)
    have hx4 : x ∈ ball a 4 := by
      have htri := dist_triangle x o a
      rw [dist_comm o a] at htri
      have hxo : dist x o < 1 := hx
      have hao : dist a o < 1 := ha
      change dist x a < 4
      linarith only [htri, hxo, hao]
    have hscore' : weakSymmetryEnergy hu P₀ a (2 * (4 : ℝ)) < δf := by
      simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using
        hscore.trans_le (min_le_right δn δf)
    have hsep : (1 / 4000 : ℝ) * 4 ≤ ‖P₀ᗮ.starProjection (x - a)‖ := by
      linarith only [hnormal]
    obtain ⟨s, hs, hball, hrank, hgain⟩ := hfarParameters o hu hstat henergy a ha2
      (R := 4) (by norm_num) le_rfl P₀ x hx4 hscore' hsep
    have hspos : 0 < s := (mul_pos hσf (by norm_num : (0 : ℝ) < 4)).trans_le hs.1
    have hslow : min σn σf * infDist x T ≤ s := by
      have ht3 : infDist x T < 3 := (hdistT x hx).2
      calc
        min σn σf * infDist x T ≤ min σn σf * 3 :=
          mul_le_mul_of_nonneg_left ht3.le hσ.le
        _ ≤ σf * 4 := by nlinarith only [min_le_right σn σf, hσf]
        _ ≤ s := hs.1
    have hshigh : s ≤ (1 / 2 : ℝ) := by nlinarith only [hs.2]
    rw [hP₀] at hrank
    exact ⟨s, hspos, hslow, hshigh, hball, hspos, hball,
      P₀ ⊔ Submodule.span ℝ
        ({P₀ᗮ.starProjection (x - a)} : Set (EuclideanSpace ℝ (Fin d))),
      hrank, hgain⟩

end DeGiorgi
end
