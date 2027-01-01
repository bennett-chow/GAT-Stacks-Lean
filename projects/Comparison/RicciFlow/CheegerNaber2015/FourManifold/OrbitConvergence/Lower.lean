import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.ShellTransfer

/-! The annular lower densities give the sharp lower limit for original tip volumes. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian.VolumeComparison
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ]
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  (μ : ∀ i, Measure (X i)) [∀ i, SFinite (μ i)]

/-- Ordinary small-ball volume on every region a positive distance from the cone point
gives sharp unit-ball lower semicontinuity even though the cone tip can be singular. -/
theorem eventually_lt_unit_volume_of_annular_lower
    (hGH : TendstoPointedGromovHausdorff X p (orbitProjection Γ 0))
    (hfinite : ∀ i, μ i (ball (p i) 1) ≠ ⊤)
    (hl : ∀ c : ℝ, 0 < c → c < euclideanUnitBallVolume 4 → ∀ t : ℝ, 0 < t →
      ∃ ρ > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ ρ → ∀ᶠ i in atTop, ∀ z,
        t ≤ dist z (p i) → dist z (p i) ≤ 2 →
          ENNReal.ofReal (c * s ^ 4) ≤ μ i (ball z s))
    {u : ℝ} (hu : u < euclideanUnitBallVolume 4 / (Fintype.card Γ : ℝ)) :
    ∀ᶠ i in atTop, u < (μ i).real (ball (p i) 1) := by
  let w := euclideanUnitBallVolume 4
  let N : ℝ := Fintype.card Γ
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos
  have hw : 0 < w := euclideanUnitBallVolume_pos _
  have hNu : N * u < w := by simpa only [mul_comm] using (lt_div_iff₀ hN).mp hu
  let F (t : ℝ) := (w - t) * ((1-t)^4 - t^4)
  have hFc : Continuous F := by dsimp only [F]; fun_prop
  have hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), N * u < F t :=
    ((hFc.tendsto 0).eventually_const_lt (by simpa [F] using hNu)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hwt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < w := (eventually_lt_nhds hw).filter_mono nhdsWithin_le_nhds
  have hthird : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/3 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/3)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,htw,ht₁,hgain⟩ := (hpos.and (hwt.and (hthird.and hf))).exists
  let R := 1-t
  let c := w-t
  have hc : 0 < c := sub_pos.mpr htw
  have hc' : c < w := sub_lt_self _ ht
  have htR : t ≤ R := by dsimp [R]; linarith
  obtain ⟨ρ,hρ,hsmall⟩ := hl c hc hc' (t/2) (half_pos ht)
  let s := min ρ (t/4)
  have hs : 0 < s := lt_min hρ (by positivity)
  have hst : s ≤ t/4 := min_le_right .. 
  let L := (c * s ^ 4) * (w * (R ^ 4 - t ^ 4))
  let G (δ : ℝ) := (N * (w * (s + 3*δ)^4)) * u
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hgap : G 0 < L := by
    change N*u < c*(R^4-t^4) at hgain
    have h := mul_lt_mul_of_pos_left hgain (mul_pos hw (pow_pos hs 4))
    dsimp [G,L]
    linarith only [h]
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), G δ < L :=
    ((hG.tendsto 0).eventually_lt_const hgap).filter_mono nhdsWithin_le_nhds
  have hdt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < t/10 :=
    (eventually_lt_nhds (by positivity : 0 < t/10)).filter_mono nhdsWithin_le_nhds
  have hd₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδt,hδ₁,hGL⟩ := (hpos.and (hdt.and (hd₁.and he))).exists
  have hR : R + s + 3*δ ≤ 1 := by dsimp [R]; linarith
  have hC := eventually_shell_mass_comparison Γ μ hGH ht htR hs hδ hδ₁
    (by linarith : 3*δ ≤ t/2) hR (hsmall s hs (min_le_left ..))
  filter_upwards [hC] with i hi
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (hfinite i)) hi
  have hdiff : 0 ≤ R^4-t^4 := sub_nonneg.mpr (pow_le_pow_left₀ ht.le htR _)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast] at hreal
  change (ENNReal.ofReal (c * s ^ 4)).toReal * (ENNReal.ofReal (w * (R ^ 4 - t ^ 4))).toReal ≤
    N * (ENNReal.ofReal (w * (s + 3 * δ) ^ 4)).toReal * (μ i).real (ball (p i) 1) at hreal
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg hs.le _)),
    ENNReal.toReal_ofReal (mul_nonneg hw.le hdiff),
    ENNReal.toReal_ofReal (mul_nonneg hw.le (by positivity : 0 ≤ (s+3*δ)^4))] at hreal
  have hK : 0 < N * (w * (s+3*δ)^4) := by positivity
  apply (mul_lt_mul_iff_right₀ hK).mp
  exact hGL.trans_le hreal

end DifferentialGeometry.FourManifold
