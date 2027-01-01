/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.WeightedProductEnergy

/-! # The weighted cost of an actual scalar pairing with a squared cap

Two genuine Cauchy--Schwarz inequalities against the same moving kernel
measure give the cost used for the additional adjoint-gradient term.
Continuity on the original compact source supplies every integrability.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise square cap for a genuine continuous pairing yields its
weighted spacetime error bound. No moment or integrability premise is
supplied; all three energies are the actual same-kernel integrals. -/
theorem closedTangent_weighted_pairing_cost_of_square_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (F Q G : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ))
    (hQ : ContinuousOn (Function.uncurry Q) (Icc c d ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Icc c d ×ˢ univ))
    (hF₀ : ∀ r ∈ Icc c d, ∀ x, 0 ≤ F r x)
    (hQ₀ : ∀ r ∈ Icc c d, ∀ x, 0 ≤ Q r x) (hC : 0 ≤ C)
    (hcap : ∀ r ∈ Icc c d, ∀ x, (G r x) ^ 2 ≤ C * Q r x) :
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    (∀ r ∈ Icc c d, Integrable (fun x => F r x*|G r x|) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, F r x*|G r x| ∂ν r) (Icc c d) ∧
      (∫ r in c..d, ∫ x, F r x*|G r x| ∂ν r) ≤
        Real.sqrt (∫ r in c..d, ∫ x, F r x ∂ν r)*
          Real.sqrt (C*(Real.sqrt (∫ r in c..d, ∫ x, F r x^2 ∂ν r)*
            Real.sqrt (∫ r in c..d, ∫ x, Q r x^2 ∂ν r))) := by
  intro ν
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hmoving (A : ℝ → M → ℝ)
      (hA : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ univ)) :
      ContinuousOn (fun r => ∫ x, A r x ∂ν r) (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans_lt hdT)) hTb p
      htime A hA
  have hspace (r : ℝ) (hr : r ∈ Icc c d) (A : ℝ → M → ℝ)
      (hA : ContinuousOn (Function.uncurry A) (Icc c d ×ˢ univ)) : Integrable (A r) (ν r) := by
    let : IsProbabilityMeasure (ν r) :=
      hK.isProbabilityMeasure_conjugate (htime hr).1 (htime hr).2 hTb p
    have hs : Continuous (A r) := hA.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFG₂ : ContinuousOn (Function.uncurry (fun r x => F r x*G r x^2))
      (Icc c d ×ˢ univ) := by intro z hz; exact (hF z hz).mul ((hG z hz).pow 2)
  have hFQ : ContinuousOn (Function.uncurry (fun r x => F r x*Q r x))
      (Icc c d ×ˢ univ) := by intro z hz; exact (hF z hz).mul (hQ z hz)
  have hFG : ContinuousOn (Function.uncurry (fun r x => F r x*|G r x|))
      (Icc c d ×ˢ univ) := by intro z hz; exact (hF z hz).mul (hG z hz).abs
  have first := weighted_abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd
    hdT hTb p F (fun _ _ => 1) G hF continuousOn_const hG hF₀
  simp only [one_mul,one_pow,mul_one] at first
  have second := abs_product_time_integrable_and_le_sqrt_energies hK hg hac hcd hdT hTb
    p F Q hF hQ
  have hFQabs (r : ℝ) (hr : r ∈ Icc c d) :
      (∫ x, |F r x*Q r x| ∂ν r) = ∫ x, F r x*Q r x ∂ν r := by
    apply integral_congr_ae
    filter_upwards with x
    exact abs_of_nonneg (mul_nonneg (hF₀ r hr x) (hQ₀ r hr x))
  have hFQbound : (∫ r in c..d, ∫ x, F r x*Q r x ∂ν r) ≤
      Real.sqrt (∫ r in c..d, ∫ x, F r x^2 ∂ν r)*
        Real.sqrt (∫ r in c..d, ∫ x, Q r x^2 ∂ν r) := by
    convert second.2 using 1
    apply intervalIntegral.integral_congr
    intro r hr
    exact (hFQabs r (by simpa only [uIcc_of_le hcd] using hr)).symm
  have hpoint (r : ℝ) (hr : r ∈ Icc c d) :
      (∫ x, F r x*G r x^2 ∂ν r) ≤ C*(∫ x, F r x*Q r x ∂ν r) := by
    have h := integral_mono (hspace r hr _ hFG₂) ((hspace r hr _ hFQ).const_mul C)
      (fun x => by
        have hb := mul_le_mul_of_nonneg_left (hcap r hr x) (hF₀ r hr x)
        nlinarith only [hb])
    simpa only [integral_const_mul] using h
  have ht := intervalIntegral.integral_mono_on (μ := volume) hcd
    ((hmoving _ hFG₂).intervalIntegrable_of_Icc hcd)
    (((hmoving _ hFQ).intervalIntegrable_of_Icc hcd).const_mul C) hpoint
  rw [intervalIntegral.integral_const_mul] at ht
  have henergy := ht.trans (mul_le_mul_of_nonneg_left hFQbound hC)
  exact ⟨fun r hr => hspace r hr _ hFG,first.1,
    first.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _))⟩

end RicciFlow.VolumeDichotomy
