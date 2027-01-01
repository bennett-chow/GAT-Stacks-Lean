/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WeylFourierAmplitudes

/-! # The amplitude correction for a smooth zeroth-order potential -/

noncomputable section
open Set Function
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.VolumeDichotomy.ParabolicFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => ℝ × E
local notation "I" => Fin (Module.finrank ℝ E)
local notation "P" => ℝ × ℝ × (E →L[ℝ] ℝ)

/-- The potential only changes the term carrying one extra parabolic scale. -/
def potentialAmplitudeStep (A : X → Matrix I I ℝ) (β : X → I → ℝ) (c : X → ℝ)
    (a : P → X → ℂ) (θ : P) (z : X) : ℂ :=
  amplitudeStep A β a θ z - (θ.1 : ℂ) * (c z : ℂ) *
    (a θ z / parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2)

/-- The existing principal symbol controls the smooth-potential amplitude on
exactly the same parameter domain, including zero scale. -/
theorem potentialAmplitudeStep_smooth {Ω : Set X} (op : IsOpen Ω)
    {A : X → Matrix I I ℝ} {β : X → I → ℝ} {c : X → ℝ} {a : P → X → ℂ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (freqDomain ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (uncurry (potentialAmplitudeStep A β c a)) (freqDomain ×ˢ Ω) := by
  have symbol : ContDiffOn ℝ ∞ (fun p : P × X =>
      parabolicPrincipalSymbol (A p.2) p.1.2.1 p.1.2.2) (freqDomain ×ˢ Ω) :=
    contDiffOn_parabolicPrincipalSymbol
      (fun i j => (sA i j).comp contDiffOn_snd fun _ h => h.2)
      (by fun_prop) (by fun_prop)
  have quotient : ContDiffOn ℝ ∞ (fun p : P × X => a p.1 p.2 /
      parabolicPrincipalSymbol (A p.2) p.1.2.1 p.1.2.2) (freqDomain ×ˢ Ω) := by
    simpa only [uncurry_def,div_eq_mul_inv] using! sa.mul
      (symbol.fun_inv fun p hp => parabolicPrincipalSymbol_ne_zero (pos p.2 hp.2) hp.1)
  have scale : ContDiffOn ℝ ∞ (fun p : P × X => (p.1.1 : ℂ)) (freqDomain ×ˢ Ω) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (by fun_prop)
  have pot : ContDiffOn ℝ ∞ (fun p : P × X => (c p.2 : ℂ)) (freqDomain ×ˢ Ω) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (sc.comp contDiffOn_snd fun _ hp => hp.2)
  exact (amplitudeStep_smooth op sA sB pos sa).sub ((scale.mul pot).mul quotient)

/-- Adding a smooth potential preserves the exact compact test support. -/
theorem potentialAmplitudeStep_tsupport (A : X → Matrix I I ℝ) (β : X → I → ℝ)
    (c : X → ℝ) (a : P → X → ℂ) (θ : P) :
    tsupport (potentialAmplitudeStep A β c a θ) ⊆ tsupport (a θ) := by
  apply (tsupport_sub _ _).trans
  apply union_subset (amplitudeStep_tsupport A β a θ)
  exact tsupport_mul_subset_right.trans (by
    simpa only [div_eq_mul_inv] using
      (tsupport_mul_subset_left : tsupport (fun z => a θ z *
        (parabolicPrincipalSymbol (A z) θ.2.1 θ.2.2)⁻¹) ⊆ tsupport (a θ)))

end RicciFlow.VolumeDichotomy.Closing
