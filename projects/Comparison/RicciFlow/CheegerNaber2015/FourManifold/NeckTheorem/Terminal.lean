/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckTheorem.Scale

/-! The outer good-scale group and the entire original terminal neck of Lemma 8.39. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius Metric.SplitCone
  DifferentialGeometry.Geometry VolumeScales
local notation "V" => Coordinates 4
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- This is the interval estimate (8.43)–(8.45) with two independent tolerances. The
density of the outer model need only be accurate enough for the interior chart producer. -/
theorem annularVolumeDrop_lt_on_terminal_interval {M : Type*} [TopologicalSpace M]
    [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 4) M}
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-3 * δ)) {x : M} {α N : ℕ} {η m : ℝ}
    (hgood : annularVolumeDrop g δ x (dyadicRadius α) < δ)
    (houter : logVolumeRatio g δ x (dyadicRadius α) < m + η)
    (hinner : m - δ ≤ logVolumeRatio g δ x (dyadicRadius (α + N) / 4)) :
    ∀ j : Fin (N+1), annularVolumeDrop g δ x (dyadicRadius (α+j)) < 2*δ+η := by
  have H := logVolumeRatio_monotoneOn g hg hδ (by simpa [mul_neg] using hRic) x
  intro j
  let s := dyadicRadius (α+j)
  have hs : 0 < s := dyadicRadius_pos _
  have hl := H (div_pos (dyadicRadius_pos (α+N)) (by norm_num : (0:ℝ) < 4))
    (show 0 < s/4 by positivity)
    (show dyadicRadius (α + N) / 4 ≤ s/4 by
      dsimp [s]; linarith [dyadicRadius_antitone (show α+j ≤ α+N by omega)])
  have hu := H (show 0 < 4*s by positivity)
    (show 0 < 4*dyadicRadius α by positivity [dyadicRadius_pos α])
    (show 4*s ≤ 4*dyadicRadius α by
      dsimp [s]; linarith [dyadicRadius_antitone (Nat.le_add_right α j)])
  have hmid := H (div_pos (dyadicRadius_pos α) (by norm_num : (0:ℝ) < 4)) (dyadicRadius_pos α)
    (show dyadicRadius α/4 ≤ dyadicRadius α by linarith [dyadicRadius_pos α])
  have hsgn := H (show 0 < s/4 by positivity) (show 0 < 4*s by positivity)
    (show s/4 ≤ 4*s by linarith)
  have hd := (abs_lt.mp hgood).2
  change logVolumeRatio g δ x (4*dyadicRadius α) - logVolumeRatio g δ x (dyadicRadius α/4) < δ at hd
  change |logVolumeRatio g δ x (4*s) - logVolumeRatio g δ x (s/4)| < _
  rw [abs_of_nonneg (sub_nonneg.mpr hsgn)]
  linarith

/-- Starting from one original good dyadic scale, its marked quotient works for every
later scale passing the paper's terminal volume test. No upper density error comparable
to the *input* delta is assumed or needed. -/
theorem HasMeasuredFixedWindowCatalogue.terminal {v : ℝ}
    {models : Finset (RoundSphereQuotient.{0, 0} V 3)}
    (H : HasMeasuredFixedWindowCatalogue (Real.exp (-6) / 4 ^ 4 * v) models) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ α : ℕ, annularVolumeDrop g δ x (dyadicRadius α) < δ →
      ∃ Q ∈ models, IsMeasuredDyadicModel g hg δ x α Q ε ∧ ∀ N : ℕ,
        Real.log (Nat.card Q.Γ) - δ ≤ logVolumeRatio g δ x (dyadicRadius (α + N) / 4) →
        ∃ P, IsDyadicQuotientNeck g x Q α N ε P := by
  obtain ⟨γ,hγ,hglue⟩ := exists_exact_neck_of_marked_chart_family models hε
  obtain ⟨t,ht,Hinner⟩ := H.dyadic hγ
  let η := min ε (min γ (t/4))
  have hη : 0 < η := lt_min hε (lt_min hγ (by positivity))
  obtain ⟨t₀,ht₀,Hfirst⟩ := H.dyadic hη
  refine ⟨min t₀ (t/4),lt_min ht₀ (by positivity),?_⟩
  intro δ hδ hδ' M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp x hx α hgood
  have hdt₀ := hδ'.trans (min_le_left ..)
  have hdt := hδ'.trans (min_le_right ..)
  have hηγ : η ≤ γ := (min_le_right ..).trans (min_le_left ..)
  have hηt : η ≤ t/4 := (min_le_right ..).trans (min_le_right ..)
  have hηε : η ≤ ε := min_le_left ..
  obtain ⟨Q,hQ,hm⟩ := Hfirst M g hg p δ hδ.le hdt₀ hRic hvp x hx α (hgood.trans_le hdt₀)
  obtain ⟨e₀,he₀⟩ := hm.shell
  refine ⟨Q,hQ,⟨hm.based.mono hηε,hm.density.trans_le hηε,e₀,he₀.mono hηε⟩,?_⟩
  intro N hβ
  have hl := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  have hupper := (abs_lt.mp hm.density).2
  have hb := annularVolumeDrop_lt_on_terminal_interval hg hδ.le (by simpa [neg_mul] using hl)
    hgood (show logVolumeRatio g δ x (dyadicRadius α) < Real.log (Nat.card Q.Γ) + η by linarith) hβ
  have hs (j : Fin (N+1)) : ∃ D ∈ models, (j = 0 → D = Q) ∧
      HasMarkedDyadicShell g x (α+j) γ D := by
    by_cases hj : j = 0
    · subst j; exact ⟨Q,hQ,fun _ => rfl,by simpa using ⟨e₀,he₀.mono hηγ⟩⟩
    obtain ⟨D,hD,hd⟩ := Hinner M g hg p δ hδ.le (by linarith) hRic hvp x hx _
      ((hb j).trans_le (by linarith))
    exact ⟨D,hD,fun hz => (hj hz).elim,hd.shell⟩
  choose D hD hfirst e he using hs
  rw [← hfirst 0 rfl]
  exact hglue M g x α N D e hD he

end DifferentialGeometry.FourManifold
