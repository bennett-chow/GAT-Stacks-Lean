/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassBound
import RicciFlow.VolumeDichotomy.MinimalConjugateMovingTraceGrowth

/-! # Mass one from the actual potential cutoff and terminal fundamental trace -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the actual canonical model, subprobability plus the fundamental terminal
trace already forces mass one. The lower bound uses compact tests and their
vanishing genuine heat residual; stochasticity is a conclusion. -/
theorem IsMinimalConjugateDensity.measure_univ_eq_one_of_potential_cutoff
    {hn : normalizedGradientRicciSoliton g f} (hdim : Module.finrank ℝ E = 4)
    {Q : ℝ} (hQ : 0 < Q) {l h : ℝ} {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity (localSignScaledMetric hn Q hQ) l h p ν k)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) (hh : h < Q)
    {a : ℝ} (ha : a ∈ Ioo l h) : ν a univ = 1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsFiniteMeasure (ν a) := ⟨(hm a ha).trans_lt (by simp)⟩
  let M₀ := (ν a).real univ
  have hMle : M₀ ≤ 1 := by
    simpa only [M₀,Measure.real,ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) (hm a ha)
  obtain ⟨χ,C,hχ,hC,hunit,hone,hzero,hdχ⟩ := exists_potential_cutoff_profile
  have hlower (R : ℝ) (hR : 0 < R) :
      regularitySpatialCutoff hn Q χ R h p-4*C/(Q*R)*(h-a) ≤ M₀ := by
    let F := fun t => ∫ x, regularitySpatialCutoff hn Q χ R t x*k t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)
    have hdiff : ∀ t ∈ Ioo l h, DifferentiableAt ℝ F t := fun t ht =>
      (H.fundamental.regularitySpatialCutoff_pairing_hasDerivAt
        hQ hh hχ hzero hR ht).differentiableAt
    have hderiv : ∀ t ∈ Ioo l h, deriv F t ≤ 4*C/(Q*R) := fun t ht =>
      H.regularitySpatialCutoff_pairing_deriv_le hdim hQ hm hh hχ hC hzero hdχ hR ht
    have htrace := H.regularitySpatialCutoff_density_trace hQ hm (ha.1.trans ha.2) hh hχ hzero hR
    have hlow := terminal_trace_lower_bound_of_deriv_le_div ha hdiff hderiv htrace
    have hcont : Continuous (regularitySpatialCutoff hn Q χ R a) :=
      (hχ.contMDiff.comp ((scalarCanonicalPotential_smooth hn (a/Q)).div_const R)).continuous
    have hint : Integrable (regularitySpatialCutoff hn Q χ R a) (ν a) :=
      (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          change |χ (scalarCanonicalPotential hn (a/Q) x/R)| ≤ 1
          rw [abs_of_nonneg (hunit _).1]
          exact (hunit _).2)
    have hFa : F a ≤ M₀ := by
      change (∫ x, regularitySpatialCutoff hn Q χ R a x*k a x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ a)) ≤ M₀
      rw [← H.integral_eq_density ha (regularitySpatialCutoff hn Q χ R a)]
      have hi := integral_mono hint (integrable_const (1 : ℝ)) (fun x => (hunit _).2)
      simpa only [integral_const,smul_eq_mul,mul_one,M₀] using hi
    exact hlow.trans hFa
  let R := fun n : ℕ => (n : ℝ)+1
  have hRpos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hRtop : Tendsto R atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hevent : ∀ᶠ n in atTop, 1-4*C/(Q*R n)*(h-a) ≤ M₀ := by
    filter_upwards [hRtop.eventually (eventually_gt_atTop (scalarCanonicalPotential hn (h/Q) p))]
      with n hlevel
    have hvalue : regularitySpatialCutoff hn Q χ (R n) h p = 1 :=
      hone _ ((div_le_one (hRpos n)).mpr hlevel.le)
    simpa only [hvalue] using hlower (R n) (hRpos n)
  have hsmall : Tendsto (fun n => (4*C/Q)/(R n)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hRtop
  have hlim : Tendsto (fun n => 1-4*C/(Q*R n)*(h-a)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [div_div,zero_mul,sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hsmall.mul_const (h-a))
  have hMge : 1 ≤ M₀ := le_of_tendsto hlim hevent
  have hfinite : ν a univ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hm a ha)
  apply (ENNReal.toReal_eq_toReal_iff' hfinite (by simp : (1 : ENNReal) ≠ ⊤)).mp
  simpa only [M₀,Measure.real,ENNReal.toReal_one] using le_antisymm hMle hMge

end RicciFlow.VolumeDichotomy
