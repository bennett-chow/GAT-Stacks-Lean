/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialAmplitude
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialComplex

/-! # The exact amplitude integration by parts with a smooth potential -/

noncomputable section
open Set Filter Function MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "X" => ℝ × E
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "P" => ℝ × ℝ × (E →L[ℝ] ℝ)
local notation "μ" => Measure.prod (volume : Measure ℝ) (modelHaar (E := E))

theorem integral_potentialAmplitudeStep {Ω K : Set X}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : X → Matrix Idx Idx ℝ} {β : X → Idx → ℝ} {c u : X → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (hp : ∀ z ∈ Ω, (A z).PosDef)
    (hc : ContDiffOn ℝ ∞ c Ω)
    (hu : StationaryPotentialDistributionalEquation (modelHaar (E := E)) A β c u Ω)
    {a : P → X → ℂ} (ha : ContDiffOn ℝ ∞ (uncurry a) (freqDomain ×ˢ Ω))
    (θ : P) (hθ : θ ∈ freqDomain) (hh : θ.1 ≠ 0) (hs : tsupport (a θ) ⊆ K) :
    let w := wave (phase θ.1 θ.2.1 θ.2.2)
    (∫ z in K, (u z : ℂ) * (w z * a θ z) ∂μ) =
      (θ.1 : ℂ) * ∫ z in K, (u z : ℂ) * (w z * potentialAmplitudeStep A β c a θ z) ∂μ := by
  intro w
  let p := fun z => parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2
  let b := fun z => a θ z / p z
  have hne (z : X) (hz : z ∈ Ω) : p z ≠ 0 := parabolicPrincipalSymbol_ne_zero (hp z hz) hθ
  have slice {f : P → X → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (freqDomain ×ˢ Ω)) :
      ContDiffOn ℝ ∞ (f θ) Ω :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨hθ,hz⟩
  have hpcont : ContDiffOn ℝ ∞ p Ω :=
    contDiffOn_parabolicPrincipalSymbol hA contDiffOn_const contDiffOn_const
  have hb : ContDiffOn ℝ ∞ b Ω := by
    simpa only [b, div_eq_mul_inv] using (slice ha).mul (hpcont.fun_inv hne)
  have hbs : tsupport b ⊆ K := by
    simp only [b,div_eq_mul_inv]; exact tsupport_mul_subset_left.trans hs
  have htest : tsupport (fun y => w y * b y) ⊆ K := tsupport_mul_subset_right.trans hbs
  have hw := wave_smooth (phase θ.1 θ.2.1 θ.2.2)
  have hzero := integral_potential_adjoint_eq_zero hΩ hA hβ hc hu
    ((hw.contDiffOn.mul hb).contDiff_of_tsupport_subset hΩ (htest.trans hKΩ))
    (hK.of_isClosed_subset (isClosed_tsupport _) htest) (htest.trans hKΩ)
  let T := fun z => adjoint A β (fun y => w y*b y) z + (c z : ℂ) * (w z*b z)
  have hTs : tsupport T ⊆ K := (tsupport_add _ _).trans
    (union_subset ((adjoint_tsupport _ _ _).trans htest)
      (tsupport_mul_subset_right.trans htest))
  have vanish (z : X) (hz : z ∉ K) : (u z : ℂ)*T z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (hTs ht)), mul_zero]
  have hzeroK : (∫ z in K, (u z : ℂ)*T z ∂μ) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero vanish]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => vanish z (fun hk => hz (hKΩ hk)))] at hzero
    exact hzero
  let n := potentialAmplitudeStep A β c a θ
  have hsum : (∫ z in K, (u z : ℂ)*(w z*a θ z) - (θ.1 : ℂ)*((u z : ℂ)*(w z*n z)) ∂μ) = 0 := by
    calc
      _ = ∫ z in K, (θ.1 : ℂ)^2*((u z : ℂ)*T z) ∂μ := by
        apply setIntegral_congr_fun hK.measurableSet
        intro z hz
        have hid := adjoint_wave hΩ (hKΩ hz) hA hβ hb θ.1 θ.2.1 hh θ.2.2
        change (θ.1 : ℂ)^2 * adjoint A β (fun y => w y*b y) z =
          w z * (p z*b z + _ + _) at hid
        have he : p z*b z = a θ z := by dsimp only [b]; field_simp [hne z (hKΩ hz)]
        rw [he] at hid
        change _ - (θ.1 : ℂ)*((u z : ℂ)*(w z*
          (-(transport θ.2.2 A β b z + (θ.1 : ℂ)*adjoint A β b z) -
            (θ.1 : ℂ)*(c z : ℂ)*b z))) = _
        dsimp only [T]
        linear_combination -(u z : ℂ) * hid
      _ = 0 := by rw [integral_const_mul, hzeroK, mul_zero]
  have intg (g : X → ℂ) (hg : ContinuousOn g Ω) (hgs : tsupport g ⊆ K) :
      IntegrableOn (fun z => (u z : ℂ)*(w z*g z)) K μ :=
    (integrable_test hK hKΩ hu.1 ((hw.continuous.continuousOn.mul hg).mono hKΩ)
      (tsupport_mul_subset_right.trans hgs)).integrableOn
  have hi := intg n (slice (potentialAmplitudeStep_smooth hΩ hA hβ hc hp ha)).continuousOn
    ((potentialAmplitudeStep_tsupport A β c a θ).trans hs)
  rw [integral_sub (intg _ (slice ha).continuousOn hs) (hi.const_mul _), integral_const_mul] at hsum
  exact sub_eq_zero.mp hsum

end RicciFlow.VolumeDichotomy.Closing
