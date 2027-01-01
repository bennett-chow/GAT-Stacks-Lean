/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Volume
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowModel.Tolerance

/-! Original Ricci-flat annuli at infinity under the Euclidean volume growth of Corollary 8.85. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
variable {M : Type} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ V₄) := ⟨by simp⟩

/-- At all sufficiently large radii there are smooth quotient annuli on the given
Ricci-flat manifold. The pulled metric and its first Cartesian derivative converge to
Euclidean, and the same mark observes the two-ball and original asymptotic density. -/
theorem exists_round_annuli_at_infinity (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∃ models : Finset (RoundSphereQuotient.{0,0} V₄ 3),
      (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (AVR g p).toReal ≤ 1) ∧
      ∀ {a b ε : ℝ}, 0 < a → a ≤ b → b < 4 → 0 < ε → ∀ᶠ s : ℝ in atTop, ∀ hs : 0 < s,
      let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
      ∃ Q ∈ models, HasRoundQuotientApproximation G (hg.scaleMetric _ _) p Q 2 ε ∧
        |logVolumeRatio g 0 p s - Real.log (Nat.card Q.Γ)| < ε ∧
        ∃ e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
          IsMarkedC1RoundShellApproximation Q G p a b ε e := by
  have hzero (z : M) : Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) = 0 := by
    rw [(normSq0S_eq_zero_iff ..).mpr (hflat z),Real.sqrt_zero]
  have hRic : RicciBoundedBelow g 0 := by
    simpa using ricciBoundedBelow_of_metricRicci_norm_le g 0 (fun z => (hzero z).le)
  have hf : AVR g p ≠ ⊤ := (PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio_le_one
    g hg hRic p).trans_lt ENNReal.one_lt_top |>.ne
  have hv := ENNReal.toReal_pos hV.ne' hf
  let v := euclideanUnitBallVolume 4 * (AVR g p).toReal
  have hω := euclideanUnitBallVolume_pos 4
  have hv' : 0 < v := mul_pos hω hv
  obtain ⟨models,hm,H⟩ := exists_finite_round_shell_models_of_fixed_window hv'
  have hdata := blowdown_volume_data g hg p hRic hV
  refine ⟨models,?_,?_⟩
  · intro Q hQ
    have hh := hm Q hQ
    change (Nat.card Q.Γ : ℝ) * (euclideanUnitBallVolume 4 * (AVR g p).toReal) ≤ _ at hh
    exact (mul_le_mul_iff_of_pos_left hω).mp (by nlinarith only [hh])
  · intro a b ε ha hab hb hε
    obtain ⟨t,ht,_,Ht⟩ := H ha hab hb hε
    filter_upwards [hdata.2.eventually_lt_const ht] with s hdrop
    intro hs
    let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
    have hR (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*0 := by
      dsimp only [G]; rw [metricRicci_norm_scale,hzero]; simp
    have hr (r : ℝ) : logVolumeRatio G 0 p r = logVolumeRatio g 0 p (s*r) := by
      simpa only [G,mul_zero] using logVolumeRatio_blowup g p (by simp) hs (k := 0) le_rfl r
    have hd : |logVolumeRatio G 0 p 4 - logVolumeRatio G 0 p (1/4)| ≤ t := by
      rw [hr,hr,show s*4 = 4*s by ring,show s*(1/4) = s/4 by ring]
      exact hdrop.le
    obtain ⟨Q,hQ,hmark,e,hℓ,_⟩ := Ht M G (hg.scaleMetric _ _) p 0 le_rfl ht.le hR
      (ENNReal.ofReal_le_of_le_toReal (hdata.1 s hs)) hd
    exact ⟨Q,hQ,hmark,by simpa only [hr,mul_one] using hℓ,e⟩

end DifferentialGeometry.FourManifold
