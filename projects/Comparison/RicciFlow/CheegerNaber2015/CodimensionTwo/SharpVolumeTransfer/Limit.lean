import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.MeasurableApproximation

/-! Sharp lower volumes on a metric pointed limit by shrinking the sampling error. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
namespace Metric

variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, SeparableSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [PseudoMetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {b : Y}

private theorem cap_transfer {n : ℕ} (hGH : TendstoPointedGromovHausdorff X p b)
    (μ : ∀ i, Measure (X i)) (ν : Measure Y) [∀ i, SFinite (μ i)] [SFinite ν]
    {R T s c C v : ℝ} (hR : 0 < R) (hs : 0 < s) (hs1 : s < 1) (hRT : R + s < T)
    (hc : 0 < c) (hC : 0 < C) (hT : ν (ball b T) ≠ ⊤)
    (hvol : Tendsto (fun i => (μ i).real (ball (p i) R)) atTop (𝓝 v))
    (hlow : ∀ y ∈ ball b T, ENNReal.ofReal (c * s ^ n) ≤ ν (ball y s))
    (hcap : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ i in atTop,
      ∀ z, μ i (ball z r) ≤ ENNReal.ofReal (C * r ^ n)) : c * v ≤ C * ν.real (ball b T) := by
  have hlim : Tendsto (fun δ : ℝ => C * (s + 3 * δ) ^ n * ν.real (ball b T))
      (𝓝[>] 0) (𝓝 (C * s ^ n * ν.real (ball b T))) := by
    have h : Continuous (fun δ : ℝ => C * (s + 3 * δ) ^ n * ν.real (ball b T)) := by fun_prop
    simpa only [mul_zero, add_zero] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min ((T - (R + s)) / 2) ((1 - s) / 3) :=
    (eventually_lt_nhds (lt_min (by linarith) (by linarith))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have h : c * s ^ n * v ≤ C * s ^ n * ν.real (ball b T) := by
    apply ge_of_tendsto hlim
    filter_upwards [hlt, hpos] with δ hδ hδpos
    obtain ⟨hδT, hδ1⟩ := lt_min_iff.mp hδ
    have hsub : ball b (R + s + 2 * δ) ⊆ ball b T := ball_subset_ball (by linarith)
    have H := hGH.compare_ball_masses μ ν hR hs hδpos
      (fun y hy => hlow y (ball_subset_ball (by linarith : R + 2 * δ ≤ T) hy))
      (hcap (s + 3 * δ) (by positivity) (by linarith))
    apply le_of_tendsto (hvol.const_mul (c * s ^ n))
    filter_upwards [H] with i hi
    have hu := hi.trans (mul_le_mul' (le_refl _) (measure_mono hsub))
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) hu
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg hs.le _)),
      ENNReal.toReal_ofReal (show 0 ≤ C * (s + 3 * δ) ^ n by positivity), measureReal_def]
      using hreal
  apply (le_of_mul_le_mul_right _ (pow_pos hs n) : c * v ≤ C * ν.real (ball b T))
  convert h using 1 <;> ring

/-- If source basepoint volumes converge to a fixed coefficient times rⁿ, the same
lower bound holds on the limit. This requires a matching sharp upper density in the
source small balls and uniform sharp lower density on bounded target regions. -/
theorem TendstoPointedGromovHausdorff.sharp_ball_volume_lower
    (hGH : TendstoPointedGromovHausdorff X p b)
    (μ : ∀ i, Measure (X i)) (ν : Measure Y) [∀ i, SFinite (μ i)] [SFinite ν]
    {n : ℕ} {w v : ℝ} (hw : 0 < w)
    (hvol : ∀ R : ℝ, 0 < R → Tendsto (fun i => (μ i).real (ball (p i) R)) atTop (𝓝 (v * R ^ n)))
    (hcap : ∀ C : ℝ, w < C → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ i in atTop,
      ∀ z, μ i (ball z r) ≤ ENNReal.ofReal (C * r ^ n))
    (hsmall : ∀ T : ℝ, 0 < T → ∀ c : ℝ, 0 < c → c < w → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ y ∈ ball b T, ∀ r : ℝ, 0 < r → r ≤ ρ → ENNReal.ofReal (c * r ^ n) ≤ ν (ball y r))
    {T : ℝ} (hT : 0 < T) (hfin : ν (ball b T) ≠ ⊤) :
    ENNReal.ofReal (v * T ^ n) ≤ ν (ball b T) := by
  have hinter (R : ℝ) (hR : 0 < R) (hRT : R < T) : v * R ^ n ≤ ν.real (ball b T) := by
    have he : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < w :=
      (show ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ from self_mem_nhdsWithin).and
        ((eventually_lt_nhds hw).filter_mono nhdsWithin_le_nhds)
    have h := he.mono fun θ hθ => by
      obtain ⟨ρ, hρ, hlow⟩ := hsmall T hT (w - θ) (sub_pos.mpr hθ.2) (by linarith)
      let s := min (min ρ ((T - R) / 2)) (1 / 2)
      have hs : 0 < s := lt_min (lt_min hρ (by linarith)) (by norm_num)
      have hρ' : s ≤ ρ := (min_le_left ..).trans (min_le_left ..)
      have hgap : s ≤ (T - R) / 2 := (min_le_left ..).trans (min_le_right ..)
      exact cap_transfer hGH μ ν hR hs (lt_of_le_of_lt (min_le_right ..) (by norm_num))
        (by linarith) (sub_pos.mpr hθ.2) (add_pos hw hθ.1) hfin (hvol R hR)
        (fun y hy => hlow y hy s hs hρ') (hcap (w + θ) (by linarith))
    have hleft : Tendsto (fun θ : ℝ => (w - θ) * (v * R ^ n)) (𝓝[>] 0) (𝓝 (w * (v * R ^ n))) := by
      have H : Continuous (fun θ : ℝ => (w - θ) * (v * R ^ n)) := by fun_prop
      simpa only [sub_zero] using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hright : Tendsto (fun θ : ℝ => (w + θ) * ν.real (ball b T))
        (𝓝[>] 0) (𝓝 (w * ν.real (ball b T))) := by
      have H : Continuous (fun θ : ℝ => (w + θ) * ν.real (ball b T)) := by fun_prop
      simpa only [add_zero] using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (mul_le_mul_iff_right₀ hw).mp (le_of_tendsto_of_tendsto hleft hright h)
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mpr
  have hh : Continuous (fun R : ℝ => v * R ^ n) := by fun_prop
  apply le_of_tendsto ((hh.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T)))
  filter_upwards [(eventually_gt_nhds hT).filter_mono (nhdsWithin_le_nhds (s := Iio T)),
    self_mem_nhdsWithin (s := Iio T)] with R hR hRT
  exact hinter R hR hRT

end Metric
