/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Annuli
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Transport
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Dyadic

/-! Quantization of asymptotic volume and the exact deck order at all large scales. -/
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

private theorem finite_value_gap {A : Type*} (F : A → ℝ) (l : ℝ) (S : Finset A) :
    ∃ η > (0:ℝ), ∀ a ∈ S, |l - F a| < η → l = F a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | insert a _ _ ih =>
    obtain ⟨η,hη,H⟩ := ih
    by_cases h : l = F a
    · exact ⟨η,hη,fun b hb ht => (Finset.mem_insert.mp hb).elim (fun he => he ▸ h)
        (fun hs => H b hs ht)⟩
    · refine ⟨min η |l-F a|,lt_min hη (abs_pos.mpr (sub_ne_zero.mpr h)),?_⟩
      intro b hb ht
      rcases Finset.mem_insert.mp hb with rfl | hs
      · exact (ht.not_ge (min_le_right ..)).elim
      · exact H b hs (ht.trans_le (min_le_left ..))

/-- The asymptotic volume ratio of a complete Ricci-flat four-manifold with Euclidean
volume growth is the reciprocal of a positive integer. The *same* integer is the deck
order of the smooth approximating spherical quotient on every sufficiently large annulus. -/
theorem exists_exact_asymptotic_group_order (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∃ (k : ℕ) (models : Finset (RoundSphereQuotient.{0,0} V₄ 3)),
      0 < k ∧ (AVR g p).toReal = (k : ℝ)⁻¹ ∧
      ∀ {a b ε : ℝ}, 0 < a → a ≤ b → b < 4 → 0 < ε → ∀ᶠ s : ℝ in atTop, ∀ hs : 0 < s,
      let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
      ∃ Q ∈ models, Nat.card Q.Γ = k ∧
        HasRoundQuotientApproximation G (hg.scaleMetric _ _) p Q 2 ε ∧
        ∃ e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
          IsMarkedC1RoundShellApproximation Q G p a b ε e := by
  classical
  have hzero (z : M) : Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) = 0 := by
    rw [(normSq0S_eq_zero_iff ..).mpr (hflat z),Real.sqrt_zero]
  have hRic : RicciBoundedBelow g 0 := by
    simpa using ricciBoundedBelow_of_metricRicci_norm_le g 0 (fun z => (hzero z).le)
  have hf : AVR g p ≠ ⊤ := (PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio_le_one
    g hg hRic p).trans_lt ENNReal.one_lt_top |>.ne
  let ν := (AVR g p).toReal
  have hν : 0 < ν := ENNReal.toReal_pos hV.ne' hf
  obtain ⟨models,_,H⟩ := exists_round_annuli_at_infinity g hg p hflat hV
  obtain ⟨η,hη,hgap⟩ := finite_value_gap (fun Q : RoundSphereQuotient V₄ 3 =>
    Real.log (Nat.card Q.Γ)) (-Real.log ν) models
  have hlim := tendsto_logVolumeRatio_at_infinity g hg p hRic hV
  have hnear := Metric.tendsto_nhds.mp hlim (η/2) (half_pos hη)
  have horder {s : ℝ} (hs : dist (logVolumeRatio g 0 p s) (-Real.log ν) < η/2)
      {Q} (hQ : Q ∈ models) (hd : |logVolumeRatio g 0 p s - Real.log (Nat.card Q.Γ)| < η/2) :
      ν⁻¹ = (Nat.card Q.Γ : ℝ) := by
    have hd' := abs_sub_le (-Real.log ν) (logVolumeRatio g 0 p s) (Real.log (Nat.card Q.Γ))
    rw [Real.dist_eq,abs_sub_comm] at hs
    have he := hgap _ hQ (by linarith)
    have hn : 0 < (Nat.card Q.Γ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    exact Real.log_injOn_pos (inv_pos.mpr hν) hn (by simpa only [Real.log_inv] using he)
  have hex := H (a := 1) (b := 2) (ε := η/2) zero_lt_one (by norm_num) (by norm_num) (half_pos hη)
  obtain ⟨s,hs,hf₀,hclose⟩ := ((eventually_gt_atTop (0:ℝ)).and (hex.and hnear)).exists
  obtain ⟨Q₀,hQ₀,_,hℓ,_⟩ := hf₀ hs
  have hQ := horder hclose hQ₀ hℓ
  refine ⟨Nat.card Q₀.Γ,models,Nat.card_pos,by simpa only [inv_inv] using congrArg Inv.inv hQ,?_⟩
  intro a b ε ha hab hb hε
  let d := min ε (η/2)
  have hd : 0 < d := lt_min hε (half_pos hη)
  filter_upwards [H ha hab hb hd,hnear] with s hs hclose
  intro hspos
  obtain ⟨Q,hQmem,hmark,hℓ,e,he⟩ := hs hspos
  have hcount := (horder hclose hQmem (hℓ.trans_le (min_le_right ..))).symm.trans hQ
  exact ⟨Q,hQmem,by exact_mod_cast hcount,hmark.mono (min_le_left ..),
    e,he.mono (min_le_left ..)⟩

end DifferentialGeometry.FourManifold
