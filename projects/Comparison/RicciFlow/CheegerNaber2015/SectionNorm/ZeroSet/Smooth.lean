import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Measure
import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Stampacchia

/-! Second-order locality of smooth scalar functions for Riemannian volume. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Topology.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integration against the volume correction with continuous nonnegative density. -/
theorem integral_withDensity_ofReal_continuous_nonneg {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {c : X → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (φ : X → ℝ) :
    (∫ x, φ x ∂μ.withDensity (fun x => ENNReal.ofReal (c x))) = ∫ x, c x * φ x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (c x))
    (ENNReal.measurable_ofReal.comp hc.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hc0 _), smul_eq_mul]

/-- The Laplacian of a smooth function vanishes volume-almost everywhere on
its critical set, which can have positive volume. -/
theorem ae_laplacian_eq_zero_on_critical_set (g : SmoothRiemannianMetric I M)
    (e : C^∞⟮I, M; ℝ⟯) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      mfderiv I 𝓘(ℝ, ℝ) (e : M → ℝ) x = 0 → ΔG g e x = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let a : C^∞⟮I, M; ℝ⟯ := ⟨_, normGradSqFun_contMDiff g e.contMDiff⟩
  let S := {x | a x = 0}
  have hS : MeasurableSet S := (isClosed_eq a.contMDiff.continuous continuous_const).measurableSet
  let d := ΔG g e
  let c := fun x => d x ^ 2 + 1
  let b := fun x => d x + c x
  have hd : Continuous d := (Δ_g_contMDiff g e).continuous
  have hc : Continuous c := (hd.pow 2).add continuous_const
  have hb : Continuous b := hd.add hc
  have hc0 (x : M) : 0 ≤ c x := by dsimp only [c]; positivity
  have hb0 (x : M) : 0 ≤ b x := by dsimp only [b, c]; nlinarith only [sq_nonneg (d x + 1 / 2)]
  let P := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let N := μ.withDensity (fun x => ENNReal.ofReal (c x))
  let : IsLocallyFiniteMeasure P := IsLocallyFiniteMeasure.withDensity_ofReal hb
  let : IsLocallyFiniteMeasure N := IsLocallyFiniteMeasure.withDensity_ofReal hc
  have hpair (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
      (∫ x, e x * ΔG g φ x ∂μ) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
    have h1 : Integrable (fun x => e x * ΔG g φ x) μ :=
      (e.contMDiff.continuous.mul (Δ_g_contMDiff g φ).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφ)).mul_left
    have h2 : Integrable (fun x => φ x * d x) μ :=
      (φ.contMDiff.continuous.mul hd).integrable_of_hasCompactSupport hφ.mul_right
    have h3 : Integrable (fun x => c x * φ x) μ :=
      (hc.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφ.mul_left
    have hgreen := green_second_identity_of_hasCompactSupport g e.contMDiff φ.contMDiff (Or.inr hφ)
    change (∫ x, e x * ΔG g φ x - φ x * d x ∂μ) = 0 at hgreen
    rw [integral_sub h1 h2] at hgreen
    rw [show P = _ from rfl, show N = _ from rfl,
      integral_withDensity_ofReal_continuous_nonneg μ hb hb0,
      integral_withDensity_ofReal_continuous_nonneg μ hc hc0]
    have heq (x : M) : b x * φ x = φ x * d x + c x * φ x := by dsimp only [b]; ring
    simp_rw [heq]
    rw [integral_add h2 h3]
    linarith only [hgreen]
  have heq : P.restrict S = N.restrict S :=
    restrict_eq_on_zero_energy_of_laplacian_approximants g e a (normGradSqFun_nonneg g e)
      (fun _ => e) (fun _ _ => le_rfl) (fun _ _ => tendsto_const_nhds) hpair
  change (μ.withDensity _).restrict S = (μ.withDensity _).restrict S at heq
  rw [restrict_withDensity hS, restrict_withDensity hS] at heq
  have hρ := (withDensity_eq_iff_of_sigmaFinite hb.measurable.ennreal_ofReal.aemeasurable
    hc.measurable.ennreal_ofReal.aemeasurable).mp heq
  have hloc : ∀ᵐ x ∂μ.restrict S, d x = 0 := by
    filter_upwards [hρ] with x hx
    have hh := congrArg ENNReal.toReal hx
    change (ENNReal.ofReal (b x)).toReal = (ENNReal.ofReal (c x)).toReal at hh
    rw [ENNReal.toReal_ofReal (hb0 x), ENNReal.toReal_ofReal (hc0 x)] at hh
    change d x + c x = c x at hh
    linarith only [hh]
  filter_upwards [(ae_restrict_iff' hS).mp hloc] with x hx hcrit
  exact hx (normGradSqFun_eq_zero_iff.mpr hcrit)

section Level
variable {m : ℕ} {H₁ M₁ : Type} [TopologicalSpace H₁] [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] {J : ModelWithCorners ℝ (MorseModel (m + 1)) H₁}
  [J.Boundaryless] [IsManifold J ∞ M₁] [T2Space M₁] [SigmaCompactSpace M₁]
private local instance : MeasurableSpace M₁ := borel M₁
private local instance : BorelSpace M₁ := ⟨rfl⟩

/-- At every fixed scalar level, the Laplacian of a smooth function vanishes
volume-almost everywhere there, including levels containing critical values. -/
theorem ae_laplacian_eq_zero_on_level (g : SmoothRiemannianMetric J M₁)
    (e : C^∞⟮J, M₁; ℝ⟯) (a : ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure J M₁ g, e x = a → ΔG g e x = 0 := by
  filter_upwards [ae_mfderiv_eq_zero_on_level g e.contMDiff a,
    ae_laplacian_eq_zero_on_critical_set g e] with x h₁ h₂ hx
  exact h₂ (h₁ hx)
end Level

end DifferentialGeometry
