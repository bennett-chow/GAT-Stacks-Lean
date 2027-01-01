/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the affine gauges in the incoming flow.
-/
import IncomingVolumeEquation

/-! # Changing the two background forms of the prescribed flow

A spatial correction a shifts the initial potential. The linear term
s b changes the slope and vanishes at the initial time. Both cancel
from the fundamental form at every proper time.
-/

noncomputable section

open Set Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)

/-- Subtract the affine change of background from the potential. -/
def gaugePotential (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯) (s : ℝ) :
    C^∞⟮II, V; ℝ⟯ := φ s - a - s • b

/-- The corrected potential remains jointly smooth on the open time interval. -/
theorem gauge_smooth (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯) {T : ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => gaugePotential a b φ p.1 p.2) (Ioo 0 T ×ˢ univ) := by
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × V => a p.2) :=
    a.contMDiff.comp contMDiff_snd
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × V => b p.2) :=
    b.contMDiff.comp contMDiff_snd
  exact (hφ.sub ha.contMDiffOn).sub (contMDiffOn_fst.mul hb.contMDiffOn)

/-- On a closed proper interval [l,r] the linear term costs at most
r times the uniform bound on b. -/
theorem gauge_slab (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯) {T : ℝ}
    (ha : ∃ A : ℝ, ∀ v, |a v| ≤ A) (hb : ∃ B : ℝ, ∀ v, |b v| ≤ B)
    (hslab : ∀ l r : ℝ, 0 < l → l ≤ r → r < T → ∃ K : ℝ, ∀ s ∈ Icc l r, ∀ v, |φ s v| ≤ K) :
    ∀ l r : ℝ, 0 < l → l ≤ r → r < T → ∃ L : ℝ, ∀ s ∈ Icc l r, ∀ v,
      |gaugePotential a b φ s v| ≤ L := by
  intro l r hl hlr hr
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨K, hK⟩ := hslab l r hl hlr hr
  refine ⟨K + A + r * B, ?_⟩
  intro s hs v
  change |φ s v - a v - s * b v| ≤ _
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add (hK s hs v) (hA v))) ?_
  rw [abs_mul, abs_of_pos (hl.trans_le hs.1)]
  exact mul_le_mul hs.2 (hB v) (abs_nonneg _) (hl.le.trans hlr)

/-- At the initial time only a changes the bounded upper semicontinuous
representative of the current. -/
theorem gauge_initial (a : C^∞⟮II, V; ℝ⟯) (u : V → ℝ)
    (ha : ∃ A : ℝ, ∀ v, |a v| ≤ A) (hu : UpperSemicontinuous u)
    (hub : ∃ K : ℝ, ∀ v, |u v| ≤ K) :
    UpperSemicontinuous (fun v => u v - a v) ∧ ∃ L : ℝ, ∀ v, |u v - a v| ≤ L := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨K, hK⟩ := hub
  refine ⟨?_, K + A, fun v => (abs_sub _ _).trans (add_le_add (hK v) (hA v))⟩
  simp only [sub_eq_add_neg]
  exact hu.add a.contMDiff.continuous.neg.upperSemicontinuous

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]

/-- The change of both background forms keeps the same metric.
The time derivative of the potential is not needed for this step. -/
theorem gauge_metric (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    (g : SmoothRiemannianMetric II V) (s : ℝ) {A A' χ χ' : Form F V 2}
    (hA : A = A' + manifoldDdc J a a.contMDiff)
    (hχ : χ = χ' + manifoldDdc J b b.contMDiff)
    (hg : canonicalFundamentalForm g =
      A' + s • χ' + manifoldDdc J (φ s) (φ s).contMDiff) :
    canonicalFundamentalForm g = A + s • χ +
      manifoldDdc J (gaugePotential a b φ s) (gaugePotential a b φ s).contMDiff := by
  let u := gaugePotential a b φ s
  have he : u + a + s • b = φ s := by
    unfold u gaugePotential
    abel
  have hf : manifoldDdc J (u + a + s • b) (u + a + s • b).contMDiff =
      manifoldDdc J (u + a) (u + a).contMDiff + manifoldDdc J (s • b) (s • b).contMDiff :=
    manifoldDdc_add J (u + a).contMDiff (s • b).contMDiff (u + a + s • b).contMDiff
  have h₁ : manifoldDdc J (u + a) (u + a).contMDiff =
      manifoldDdc J u u.contMDiff + manifoldDdc J a a.contMDiff :=
    manifoldDdc_add J u.contMDiff a.contMDiff (u + a).contMDiff
  have h₂ : manifoldDdc J (s • b) (s • b).contMDiff = s • manifoldDdc J b b.contMDiff :=
    manifoldDdc_smul J s b.contMDiff (s • b).contMDiff
  rw [he, h₁, h₂] at hf
  rw [hg, hA, hχ, hf, smul_add]
  abel

end MMPCheck
end
