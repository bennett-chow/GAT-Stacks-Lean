/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviMean
import Mathlib.Topology.TietzeExtension

/-! # Removing both corrections before translating a mean test -/

open MeasureTheory Set Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {d : LeviMean Y} {a b u : Y → ℝ} {c : ℝ}

/-- The given pair of functions represents the two mean corrections. -/
def LeviMean.Represents (d : LeviMean Y) (a b : Y → ℝ) : Prop :=
  d.background = (∫ y, a y ∂d.μ) - a d.center ∧
    d.scale = (∫ y, b y ∂d.μ) - b d.center

/-- The corrected test becomes an ordinary mean inequality on adding
the background primitive and subtracting c times the reference primitive. -/
theorem LeviMean.Represents.tests_iff [T2Space Y] [OpensMeasurableSpace Y]
    (h : d.Represents a b) (hu : ContinuousOn u d.carrier)
    (ha : ContinuousOn a d.carrier) (hb : ContinuousOn b d.carrier) :
    d.Tests c u ↔ u d.center + a d.center - c * b d.center ≤
      ∫ y, u y + a y - c * b y ∂d.μ := by
  have i : Integrable (fun y => u y + a y) d.μ := (d.integrable hu).add (d.integrable ha)
  unfold LeviMean.Tests
  rw [h.1, h.2, integral_sub i
    ((d.integrable hb).const_mul c), integral_add (d.integrable hu) (d.integrable ha),
    integral_const_mul]
  constructor <;> intro hle <;> linarith

/-- Subtract the corrections after smoothing. Only values on the
carrier matter. -/
theorem LeviMean.Represents.of_lift [T2Space Y] [OpensMeasurableSpace Y]
    (h : d.Represents a b) (hu : ContinuousOn u d.carrier)
    (ha : ContinuousOn a d.carrier) (hb : ContinuousOn b d.carrier)
    (mean : u d.center ≤ ∫ y, u y ∂d.μ) :
    d.Tests c (fun y => u y - a y + c * b y) := by
  have cont : ContinuousOn (fun y => u y - a y + c * b y) d.carrier :=
    (hu.sub ha).add (continuousOn_const.mul hb)
  rw [h.tests_iff cont ha hb]
  have cancel (y : Y) : u y - a y + c * b y + a y - c * b y = u y := by ring
  simp only [cancel]
  exact mean

end Real

/-- Extension from a closed coordinate image for use in a convolution.
No estimate outside the original image is required. -/
theorem ContinuousOn.exists_chart_extension {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] {L : Set Y} {x : Y → E} {f : Y → ℝ}
    (hf : ContinuousOn f L) (emb : IsClosedEmbedding (fun y : L => x y)) :
    ∃ F : E → ℝ, Continuous F ∧ ∀ y ∈ L, F (x y) = f y := by
  let g : C(L, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' emb g
  exact ⟨F, F.continuous, fun y hy => congrFun hF (⟨y, hy⟩ : L)⟩
