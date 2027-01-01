/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarCoefficient
import ScalarCriteria
import ScalarDirections
import ScalarTraceBound

/-! # From the initial current and the scalar equation to the chart tests

The real plane coefficient w(t,v) is 2(ω(t) − A)(v,Jv). The single weak
limit in this statement is the interpretation of the prescribed initial
current in these coordinates. The trace a is four times the complex trace
of A, and s(v) is twice χ(v,Jv). The variable tr is the sum of the n
positive factors in the speed. It need only be bounded above by the
complex trace. This includes the equal factors from the real Gram matrix.
-/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff

noncomputable section
namespace MMPCheck

private theorem scalar_current_restrict {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {K L : Set E} (hKL : K ⊆ L) {f g : E → ℝ}
    (hg : ∀ x ∉ K, g x = 0) :
    (∫ x in K, f x * g x ∂μ) = ∫ x in L, f x * g x ∂μ := by
  have hs (x : E) (hx : x ∉ K) : f x * g x = 0 := by rw [hg x hx, mul_zero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hs).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := L) (fun x hx => hs x fun h => hx (hKL h))).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K L : Set E}

theorem scalar_chart_of_current (J : E ≃ₗᵢ[ℝ] E) (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K ⊆ interior L) {T : ℝ} (hT : 0 < T)
    {n : ℕ} {φ vel tr : ℝ → E → ℝ} {ρ u a : E → ℝ}
    {w : ℝ → E → E → ℝ} {s : E → E → ℝ}
    (hu : IntegrableOn u K μ)
    (hφ : ContinuousOn (fun p : ℝ × E => φ p.1 p.2) (Ioo 0 T ×ˢ K))
    (hv : ContinuousOn (fun p : ℝ × E => vel p.1 p.2) (Ioo 0 T ×ˢ K))
    (hd : ∀ t ∈ Ioo 0 T, ∀ y ∈ K, HasDerivAt (fun r => φ r y) (vel t y) t)
    (hρ : ContinuousOn ρ K) (hp : ∀ y ∈ K, 0 < ρ y)
    (he : ∀ t ∈ Ioo 0 T, ∀ y ∈ L, ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧
      tr t y = ∑ i, e i ∧ vel t y = 2 * Real.log ((∏ i, e i) / ρ y))
    (ha : ContinuousOn a L) (hs : ∀ v, ContinuousOn (s v) K)
    (htr : ∀ t ∈ Ioo 0 T, ContinuousOn (tr t) L)
    (hw : ∀ t ∈ Ioo 0 T, ∀ v, ContinuousOn (w t v) L)
    (hsum : ∀ t ∈ Ioo 0 T, ∀ y ∈ L, 4 * tr t y ≤
      a y + ∑ i, w t (stdOrthonormalBasis ℝ E i) y)
    (hf : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ ∞ (φ t) (interior K))
    (hddc : ∀ t ∈ Ioo 0 T, ∀ v, ∀ x ∈ interior K, w t v x =
      fderiv ℝ (fderiv ℝ (φ t)) x v v + fderiv ℝ (fderiv ℝ (φ t)) x (J v) (J v) +
        t * s v x)
    (hcurrent : ∀ v, ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior L →
      Tendsto (fun t => ∫ y in L, w t v y * η y ∂μ)
        (𝓝[>] 0) (𝓝 (∫ y in L, u y * scalarPlane v (J v) η y ∂μ))) :
    scalarChartTests μ n K T φ u J := by
  have hKL' := hKL.trans interior_subset
  have h0 := Ioo_mem_nhdsGT hT
  have htφ (t : ℝ) (ht : t ∈ Ioo 0 T) : ContinuousOn (φ t) K :=
    hφ.comp (Continuous.prodMk_right t).continuousOn (fun _ hy => ⟨ht, hy⟩)
  let b := stdOrthonormalBasis ℝ E
  have hmass' : ∀ᶠ t in 𝓝[>] 0, ContinuousOn (tr t) L ∧
      (∀ i, ContinuousOn (w t (b i)) L) ∧
      ∀ y ∈ L, 0 ≤ tr t y ∧ 4 * tr t y ≤ a y + ∑ i, w t (b i) y := by
    filter_upwards [h0] with t ht
    refine ⟨htr t ht, fun i => hw t ht (b i), fun y hy => ⟨?_, hsum t ht y hy⟩⟩
    obtain ⟨e, hpos, heq, _⟩ := he t ht y hy
    rw [heq]
    exact Finset.sum_nonneg (fun i _ => (hpos i).le)
  have hmass := scalar_trace_mass_le (μ := μ) (tr := tr) (w := fun t i => w t (b i))
    hK hL hKL ha hmass'
    (fun η hη hηs => ⟨fun i => ∫ y in L, u y * scalarPlane (b i) (J (b i)) η y ∂μ,
      fun i => hcurrent (b i) η hη hηs⟩)
  obtain ⟨W, r, hW, hr⟩ := hmass
  have hplane (v : E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ interior K) :
      ∃ d : ℝ, Tendsto (fun t =>
        (∫ x in K, (φ t x - u x) * scalarPlane v (J v) η x ∂μ) + t * d)
        (𝓝[>] 0) (𝓝 0) := by
    refine ⟨∫ x in K, s v x * η x ∂μ,
      scalar_coefficient_limit v (J v) hK hη hηs (w := fun t => w t v) hu (hs v) ?_ ?_⟩
    · filter_upwards [h0] with t ht
      exact ⟨htφ t ht, hf t ht, (hw t ht v).mono hKL', hddc t ht v⟩
    have hn (x : E) (hx : x ∉ K) : x ∉ tsupport η :=
      fun h => hx (interior_subset (hηs h))
    rw [scalar_current_restrict hKL' (fun x hx => scalarPlane_zero_off v (J v) (hn x hx))]
    refine (hcurrent v η hη (hηs.trans (interior_mono hKL'))).congr' ?_
    exact Eventually.of_forall fun t =>
      (scalar_current_restrict hKL' (fun x hx =>
        image_eq_zero_of_notMem_tsupport (hn x hx))).symm
  refine ⟨hu, hφ, ⟨vel, tr, ρ, W, r, hv, hd, fun t ht => (htr t ht).mono hKL', hρ, hp,
    fun t ht y hy => he t ht y (hKL' hy), hW, hr⟩, ?_, hplane⟩
  intro η hη hηs
  refine scalar_laplace_from_planes J hK hη hu ?_ (fun v => hplane v η hη hηs)
  filter_upwards [h0] with t ht
  exact (htφ t ht).integrableOn_compact hK

end MMPCheck
end
