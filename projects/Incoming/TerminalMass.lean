/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular labels at the restart.
-/
import TerminalData
import RicciFlow.Analysis.Elliptic.BoundedContinuity

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


/-- The measure of the terminal top power has a bounded Radon–Nikodym
derivative with respect to the incoming adapted measure, also after
mapping the regular labels to the target. -/
theorem terminal_mass {Y : Type*} [MeasurableSpace Y] (ι : N → Y) (emb : MeasurableEmbedding ι)
    (h k : SmoothRiemannianMetric II N) (m U : N → ℝ)
    (β σ : Form E N 2) {a c C : ℝ} (hin : TerminalData h k m U β σ a c C) :
    let n := Module.finrank ℂ E
    let M := ENNReal.ofReal (n.factorial : ℝ) • riemannianVolumeMeasure II N k
    ∃ r : Y → ℝ, Measurable r ∧ (∀ y, 0 ≤ r y) ∧ (∀ y, r y ≤ C) ∧
      (∀ x, r (ι x) = riemannianVolumeDensity h k x / m x) ∧
      M.map ι = ((adaptedVolume h m).map ι).withDensity (fun y => ENNReal.ofReal (r y)) := by
  intro n M
  obtain ⟨-, -, hc, -, -, cm, hm, -, -, -, -, -, -, hvol, -⟩ := hin
  have hd := (riemannianVolumeDensity_contMDiff h k).continuous
  have hp := riemannianVolumeDensity_pos h k
  obtain ⟨s, ms, he⟩ := emb.exists_measurable_extend (hd.measurable.div cm.measurable)
    (fun _ => ⟨0⟩)
  let r := fun y => min C (max (s y) 0)
  have mr : Measurable r := measurable_const.min (ms.max measurable_const)
  have heq (x : N) : r (ι x) = riemannianVolumeDensity h k x / m x := by
    change min C (max ((s ∘ ι) x) 0) = _
    rw [he, Pi.div_apply, max_eq_left (div_pos (hp x) (hm x)).le,
      min_eq_right ((div_le_iff₀ (hm x)).mpr (hvol x))]
  refine ⟨r, mr, fun _ => le_min hc.le (le_max_right _ _), fun _ => min_le_left _ _, heq, ?_⟩
  let b : ℝ := n.factorial
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hh : M = (riemannianVolumeMeasure II N h).withDensity
      (fun x => ENNReal.ofReal (b * riemannianVolumeDensity h k x)) := by
    dsimp only [M]
    rw [riemannianVolumeMeasure_eq_withDensity h k, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    exact (ENNReal.ofReal_mul hb.le).symm
  rw [hh]
  refine weighted_ratio_map (J := fun x => b * m x) emb.measurable
    (measurable_const.mul cm.measurable) mr (ae_of_all _ fun x => mul_pos hb (hm x)) ?_
  exact ae_of_all _ fun x => (heq x).trans (mul_div_mul_left _ _ hb.ne').symm

/-- Transfer the power estimate without taking a lower bound for the
density ratio and without assigning mass to a deleted label. -/
theorem terminal_mass_density {Y : Type*} [MeasurableSpace Y] (ι : N → Y)
    (emb : MeasurableEmbedding ι) (h k : SmoothRiemannianMetric II N) (m U : N → ℝ)
    (β σ : Form E N 2) {a c C : ℝ} (hin : TerminalData h k m U β σ a c C)
    {θ : Measure Y} (hv : HasHigherDensity ((adaptedVolume h m).map ι) θ) :
    HasHigherDensity ((ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
      riemannianVolumeMeasure II N k).map ι) θ := by
  obtain ⟨r, mr, hr, hc, -, e⟩ := terminal_mass ι emb h k m U β σ hin
  rw [e]
  exact hv.mul mr hr hc

end MMPCheck
end
