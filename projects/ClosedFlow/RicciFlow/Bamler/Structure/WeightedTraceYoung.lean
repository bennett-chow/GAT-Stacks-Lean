/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarExponentialMass
import RicciFlow.Bamler.Entropy.PointedSolitonTraceEstimates
import RicciFlow.Bamler.Entropy.PointedSolitonEnergy

/-! # The normalized weighted trace error from the actual tensor energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized weighted absolute trace is integrable and bounded by
the actual weighted tensor energy with any positive coefficient. The
dimensional remainder comes from the scalar lower bound in selfsimilarity;
no entropy bound or connectedness is required. -/
theorem IsAlmostSelfsimilar.weighted_trace_error_integrable_and_le_young
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α β : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hβ : 0 < β) :
    let F := fun t => ∫ x, |kernelSolitonTrace S.family.metric K t T p x| *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        β * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
          ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
            Real.exp (α * kernelPotential S.family.metric K t T p x)
              ∂conjugateKernelMeasure S.family.metric K T p t) +
        ((Module.finrank ℝ E : ℝ) * ε⁻¹ ^ 2 * Real.exp ((Module.finrank ℝ E : ℝ) + 1)) /
          (4 * β) := by
  let n : ℝ := Module.finrank ℝ E
  let B := fun t x => kernelSolitonTrace S.family.metric K t T p x
  let f := fun t => kernelPotential S.family.metric K t T p
  let e := fun t x => Real.exp (α * f t x)
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let D := fun t x => (T - t) * kernelSolitonDefectSq S.family.metric K t T p x * e t x
  let F := fun t => ∫ x, |B t x| * e t x ∂ν t
  let G := fun t => ∫ x, D t x ∂ν t
  let C := n * ε⁻¹ * Real.exp (n + 1) / (4 * β)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) hr2) T)
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have htime (t : ℝ) (ht : t ∈ band) : t ∈ Ioo a T :=
    ⟨hs.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hB : band ⊆ J.carrier := (Icc_subset_Icc hs.le hdT.le).trans hcarrier
  have hFc : ContinuousOn F band := by
    have hh := (integral_exp_kernelPotential_abs_trace_continuousOn S hS hK hg hTb
      (Ioo_subset_Icc_self.trans hcarrier) p α).mono (fun t ht => htime t ht)
    simpa only [F, B, e, f, ν, SolutionOn.family_metric] using hh
  have hGc : ContinuousOn G band :=
    integral_exp_kernelPotential_soliton_energy_continuousOn S hS hK hg hs.le hsd hdT hTb hB p α
  have hFi : IntegrableOn F band := hFc.integrableOn_Icc
  have hGi : IntegrableOn G band := hGc.integrableOn_Icc
  have hDc : ContinuousOn (Function.uncurry D) (band ×ˢ univ) :=
    exp_kernelPotential_soliton_energy_continuousOn S hS hK hg hs.le hsd hdT hTb hB p α
  have hpoint (t : ℝ) (ht : t ∈ band) : F t ≤ β * r ^ 2 * G t + C := by
    have htT := (htime t ht).2
    have hτ : 0 < T - t := sub_pos.mpr htT
    have hτhi : T - t ≤ ε⁻¹ * r ^ 2 := by
      have hst : T - ε⁻¹ * r ^ 2 ≤ t := ht.1
      linarith only [hst]
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime t ht).1.le htT.le hTb p
    have he : Continuous (e t) := Real.continuous_exp.comp
      (continuous_const.mul (kernelPotential_contMDiff hK (htime t ht).1.le htT hTb p).continuous)
    have hBc : Continuous (B t) := by
      have hh := kernelSolitonTrace_continuousOn S hS hK hg hTb
        (Ioo_subset_Icc_self.trans hcarrier) p
      have hc : ContinuousOn (Function.uncurry B) (Ioo a T ×ˢ univ) := by
        apply hh.congr
        intro q _
        dsimp only [Function.uncurry, B]
        rw [SolutionOn.family_metric]
      exact continuousOn_univ.mp (ContinuousOn.uncurry_left t (htime t ht) hc)
    have hi {v : M → ℝ} (hc : Continuous v) : Integrable v (ν t) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hDi : Integrable (D t) (ν t) :=
      hi (continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hDc))
    have hη : 0 < β * r ^ 2 := mul_pos hβ hr2
    have hm := h.integral_exp_potential_le hS hK hg ha hTb hflow hδε.le hα ht
    have hcoef : n * (T - t) / (4 * (β * r ^ 2)) ≤ n * ε⁻¹ / (4 * β) := by
      have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr2).mpr hτhi)
        (show 0 ≤ n / (4 * β) by positivity)
      convert hh using 1 <;> ring
    calc
      F t ≤ ∫ x, (β * r ^ 2) * D t x + (n * (T - t) / (4 * (β * r ^ 2))) * e t x ∂ν t := by
        apply integral_mono (hi (hBc.abs.mul he))
          ((hDi.const_mul (β * r ^ 2)).add ((hi he).const_mul _))
        intro x
        have hh := mul_le_mul_of_nonneg_right
          (kernelSolitonTrace_abs_le_young hK (htime t ht).1.le htT hTb p x hη)
          (Real.exp_pos (α * f t x)).le
        change |B t x| * e t x ≤
          (β * r ^ 2) * D t x + (n * (T - t) / (4 * (β * r ^ 2))) * e t x
        dsimp only [B, D, e, n] at hh ⊢
        nlinarith only [hh]
      _ = β * r ^ 2 * G t + (n * (T - t) / (4 * (β * r ^ 2))) * (∫ x, e t x ∂ν t) := by
        rw [integral_add (hDi.const_mul (β * r ^ 2)) ((hi he).const_mul _),
          integral_const_mul, integral_const_mul]
      _ ≤ β * r ^ 2 * G t + (n * (T - t) / (4 * (β * r ^ 2))) * Real.exp (n + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hm
          (show 0 ≤ n * (T - t) / (4 * (β * r ^ 2)) from
            div_nonneg (mul_nonneg hn hτ.le) (mul_nonneg (by norm_num) hη.le)))
      _ ≤ β * r ^ 2 * G t + C := by
        apply add_le_add le_rfl
        have hh := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (n + 1)).le
        simpa only [C, div_mul_eq_mul_div] using hh
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (mul_nonneg hn (inv_nonneg.mpr hε.1.le)) (Real.exp_pos _).le)
    (mul_nonneg (by norm_num) hβ.le)
  have hbound : (∫ t in band, F t) ≤
      β * r ^ 2 * (∫ t in band, G t) + ε⁻¹ * r ^ 2 * C := by
    have hh : (∫ t in band, F t) ≤ ∫ t in band, β * r ^ 2 * G t + C := by
      apply integral_mono_ae hFi ((hGi.const_mul (β * r ^ 2)).add (integrable_const C))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hpoint t ht
    rw [integral_add (hGi.const_mul (β * r ^ 2)) (integrable_const C), integral_const_mul,
      setIntegral_const, Real.volume_real_Icc_of_le hsd.le, smul_eq_mul] at hh
    have hlen : splittingEnd T ε r - splittingStart T ε r ≤ ε⁻¹ * r ^ 2 := by
      dsimp only [splittingStart, splittingEnd]
      nlinarith only [mul_nonneg hε.1.le hr2.le]
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen hC))
  refine ⟨hFi, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hbound (sq_nonneg r⁻¹)
  have heq : r⁻¹ ^ 2 * (β * r ^ 2 * (∫ t in band, G t) + ε⁻¹ * r ^ 2 * C) =
      β * (∫ t in band, G t) + n * ε⁻¹ ^ 2 * Real.exp (n + 1) / (4 * β) := by
    dsimp only [C]
    field_simp [h.radius_pos.ne', hβ.ne']
  exact hh.trans_eq heq

end RicciFlow.Bamler.Structure
