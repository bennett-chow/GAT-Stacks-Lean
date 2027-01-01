/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.LabeledCenters
import RicciFlow.CheegerNaber2015.FourManifold.Body.Recenter
import RicciFlow.CheegerNaber2015.FourManifold.Body.MovingModel

/-! Body centers satisfying the terminal estimate for the group of the marked quotient model. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- Each selected nontrivial terminal core lies well within the original outer neck scale,
leaving room for disjoint compact cuts and both endpoint collars. -/
theorem exists_deep_labeled_body_centers {v δ τ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hδτ : δ ≤ τ) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} E 3)) (N : ℕ) (c : ℝ), 0 < c ∧
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ a ∈ riemannianBallOf g p 1, ∃ i ≤ N, ∃ Q ∈ models, ∃ x : M,
        (riemannianEDistOf g x a).toReal ≤ δ / 256 * dyadicRadius i ∧
        IsLabeledBodyCenter g hg τ x i Q δ ∧
        (∀ β, IsGreatest {l : ℕ | Real.log (Nat.card Q.Γ) - τ ≤
          logVolumeRatio g δ x (dyadicRadius l / 4)} β → dyadicRadius β ≤ dyadicRadius i / 1024) ∧
        ∀ y : M,
          dyadicRadius i / 2 ≤ (riemannianEDistOf g y a).toReal →
          (riemannianEDistOf g y a).toReal ≤ 2 * dyadicRadius i →
          ENNReal.ofReal (c * dyadicRadius i) ≤ ellipticHarmonicRadius g (1/2) 2 y := by
  obtain ⟨models,N,c,hc,horders,H⟩ := exists_labeled_body_seeds hv hδ hδ₁
  refine ⟨models,N,c,hc,horders,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hp a ha
  obtain ⟨i,hi,j,Q,hQ,ht,hj,hdrop,hmodel,hlog,hstart,hAnn⟩ := H M g hg p hRic hp a ha
  let s := dyadicRadius i
  have hs : 0 < s := dyadicRadius_pos i
  let θ := Real.log (Nat.card Q.Γ) - τ
  let P (x : M) := {l : ℕ | θ ≤ logVolumeRatio g δ x (dyadicRadius l / 4)}
  have hR : RicciBoundedBelow g (-3*δ) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic
  have hR' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ)*(-δ)) := by
    simpa [mul_neg] using hR
  obtain ⟨x,hxa,hlast,hstop⟩ : ∃ x : M, (riemannianEDistOf g x a).toReal ≤ δ/256*s ∧
      (0 < θ → ∃ β, IsGreatest (P x) β) ∧ ∀ β, IsGreatest (P x) β →
        j ≤ β ∧ ∀ y ∈ riemannianBallOf g x (2*dyadicRadius β),
          logVolumeRatio g δ y (dyadicRadius β/8) < θ := by
    by_cases hθ : 0 < θ
    · obtain ⟨x,β,hjβ,hx,hβ,hy⟩ := exists_terminal_center_of_positive_volume_threshold
        g hg a hδ.le hθ hR j ((sub_le_sub_left hδτ _).trans hstart)
      refine ⟨x,hx.trans (by linarith only [hj,dyadicRadius_pos β]),fun _ => ⟨β,hβ⟩,?_⟩
      intro k hk
      obtain rfl : k = β := hk.unique hβ
      exact ⟨hjβ,hy⟩
    · refine ⟨a, ?_, fun h => (hθ h).elim, ?_⟩
      · rw [riemannianEDistOf_self, ENNReal.toReal_zero]; positivity
      · intro k hk
        have hh : k+1 ∈ P a := (le_of_not_gt hθ).trans
          (logVolumeRatio_nonneg g hg hδ.le hR' a (div_pos (dyadicRadius_pos _) (by norm_num)))
        exact (Nat.not_succ_le_self _ (hk.2 hh)).elim
  have Hd (r : ℝ) (h₁ : s/4 ≤ r) (h₂ : r ≤ 4*s) :=
    abs_logVolumeRatio_sub_le_of_nearby_center g hg hδ.le hδ₁ hδ hδ₁ hs ht h₁ h₂ hR hxa
  have hdepth β (hβ : IsGreatest (P x) β) : dyadicRadius β ≤ s/1024 := by
    have hsmall := dyadicRadius_antitone (hstop β hβ).1
    have hδs := mul_le_mul_of_nonneg_right hδ₁ hs.le
    nlinarith [hj]
  refine ⟨i,hi,Q,hQ,x,hxa,⟨ht.trans (by linarith),?_,?_,?_,hlast,fun β hβ =>
    (hstop β hβ).2⟩,hdepth,hAnn⟩
  · have h₁ := abs_le.mp (Hd (4*s) (by linarith) le_rfl)
    have h₂ := abs_le.mp (Hd (s/4) le_rfl (by linarith))
    have hmono := logVolumeRatio_monotoneOn g hg hδ.le hR' x
      (show 0 < s/4 by positivity) (show 0 < 4*s by positivity) (show s/4 ≤ 4*s by linarith)
    change |logVolumeRatio g δ x (4*s) - logVolumeRatio g δ x (s/4)| < τ
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    change logVolumeRatio g δ a (4*s) - logVolumeRatio g δ a (s/4) < δ/8 at hdrop
    linarith
  · apply hmodel.nearby (d := δ/256) (y := x) (by positivity) _ (by linarith)
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le), ← div_eq_inv_mul, div_le_iff₀ hs]
    exact hxa
  · have h₁ := abs_le.mp (Hd s (by linarith) (by linarith))
    have h₂ := abs_lt.mp hlog
    change |logVolumeRatio g δ x s - Real.log (Nat.card Q.Γ)| < τ / 2
    change -(δ/8) < logVolumeRatio g δ a s - Real.log (Nat.card Q.Γ) ∧
      logVolumeRatio g δ a s - Real.log (Nat.card Q.Γ) < δ/8 at h₂
    rw [abs_lt]
    constructor <;> linarith
end DifferentialGeometry.FourManifold
