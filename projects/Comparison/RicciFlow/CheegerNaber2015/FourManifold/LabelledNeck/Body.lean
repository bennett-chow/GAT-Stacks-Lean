/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LabelledNeck.Interior
import RicciFlow.CheegerNaber2015.FourManifold.LabelledNeck.ChartFamily

/-! Last-scale volume cutoff and the full dyadic quotient neck at a labeled body center. -/
noncomputable section
open Set Manifold Metric MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry VolumeScales
  Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The marked shell output of the one-scale annulus theorem at one original dyadic index. -/
def HasMarkedDyadicShell {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
    (j : ℕ) (γ : ℝ) (Q : RoundSphereQuotient V 3) : Prop :=
  ∃ e, IsMarkedC1RoundShellApproximation Q
    (scaleMetric ((dyadicRadius j)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g)
    p (1/4) 3 γ e

/-- Realization of the whole prescribed quotient neck from its original terminal volume
test and the marked one-scale theorem. All normalized shells after the first are
constructed from the one-scale producer on the actual volume drop at that index. -/
theorem exists_prescribed_neck_at_labeled_body_center
    (models : Finset (RoundSphereQuotient.{0, 0} V 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M)
      (α N : ℕ) (Q₀ : RoundSphereQuotient.{0, 0} V 3) (δ : ℝ), 0 < δ →
      RicciBoundedBelow g (-3*δ) → IsLabeledBodyCenter g hg δ p α Q₀ → Q₀ ∈ models →
      Real.log (Nat.card Q₀.Γ) - δ ≤ logVolumeRatio g δ p (dyadicRadius (α+N)/4) →
      HasMarkedDyadicShell g p α γ Q₀ →
      (∀ j : ℕ, α < j → j ≤ α+N → annularVolumeDrop g δ p (dyadicRadius j) < 5*δ/2 →
        ∃ Q ∈ models, HasMarkedDyadicShell g p j γ Q) →
      ∃ E, IsDyadicQuotientNeck g p Q₀ α N ε E := by
  obtain ⟨γ,hγ,H⟩ := exists_exact_neck_of_marked_chart_family models hε
  refine ⟨γ,hγ,?_⟩
  intro M _ _ _ _ _ _ _ g hg p α N Q₀ δ hδ hR hlabel hQ₀ hβ hfirst hother
  have hmono := logVolumeRatio_monotoneOn g hg hδ.le
    (by simpa [mul_neg] using hR) p
  have hpin := hlabel.neck_volume_pinching g hg hδ hR hβ
  have h (j : Fin (N+1)) : ∃ Q ∈ models, (j = 0 → Q = Q₀) ∧
      HasMarkedDyadicShell g p (α+j) γ Q := by
    by_cases h₀ : j = 0
    · subst j
      exact ⟨Q₀,hQ₀,fun _ => rfl,by simpa using hfirst⟩
    have hj : α < α+j := by
      have hj' : 0 < j.val := Nat.pos_of_ne_zero (fun hz => h₀ (Fin.ext hz))
      omega
    have hb : α+j ≤ α+N := by omega
    have hs := dyadicRadius_pos (α+j)
    have ha : 0 < dyadicRadius (α+j)/4 := by positivity
    have hc : dyadicRadius (α+j)/4 ≤ 4*dyadicRadius (α+j) := by linarith
    have hdrop := hpin _ _ (by linarith [dyadicRadius_antitone hb]) hc
      (by linarith [dyadicRadius_antitone (Nat.le_add_right α j)])
    have h' := hmono ha (ha.trans_le hc) hc
    obtain ⟨Q,hQ,hjQ⟩ := hother _ hj hb (by
      simpa only [annularVolumeDrop, abs_of_nonneg (sub_nonneg.mpr h')] using hdrop)
    exact ⟨Q,hQ,fun hz => (h₀ hz).elim,hjQ⟩
  choose Q hQ hf e he using h
  rw [← hf 0 rfl]
  exact H M g p α N Q e hQ he

end DifferentialGeometry.FourManifold
