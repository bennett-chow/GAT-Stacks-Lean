/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted descent in the given scalar normalization.
-/
import TerminalMass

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

/-- It suffices to control separate moments in the smooth reference volume.
The ambient Jacobian need not be a monomial in the coordinates for the
exceptional divisors. The small open embeds measurably in the target. -/
theorem terminal_moments {Y : Type*} [MeasurableSpace Y] (ι : N → Y)
    (emb : MeasurableEmbedding ι) (h k : SmoothRiemannianMetric II N)
    (m U : N → ℝ) (β σ : Form E N 2) {a c C : ℝ} (hin : TerminalData h k m U β σ a c C)
    {θ : Measure Y} {J₀ : N → ℝ} {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    (mj : Measurable J₀) :
    let V := riemannianVolumeMeasure II N h
    (∀ᵐ x ∂V, 0 < J₀ x) →
    Integrable (fun x => m x ^ p) V → Integrable (fun x => J₀ x ^ (-b)) V →
    θ = (V.withDensity (fun x => ENNReal.ofReal (J₀ x))).map ι →
    HasHigherDensity ((adaptedVolume h m).map ι) θ ∧
    HasHigherDensity ((ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
      riemannianVolumeMeasure II N k).map ι) θ := by
  intro V hj am aj he
  have ⟨_, _, _, _, _, cm, hm, _⟩ := hin
  let d : ℝ := (Module.finrank ℂ E).factorial
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let f := fun x => d * m x
  have mf : Measurable f := measurable_const.mul cm.measurable
  have pf (x) : 0 < f x := mul_pos hd (hm x)
  have af : Integrable (fun x => f x ^ p) V := by
    refine (am.const_mul (d ^ p)).congr (ae_of_all _ fun x => ?_)
    exact (Real.mul_rpow hd.le (hm x).le).symm
  obtain ⟨s, ms, e⟩ := emb.exists_measurable_extend (mf.div mj) (fun _ => ⟨0⟩)
  let r := fun y => max (s y) 0
  have mr : Measurable r := ms.max measurable_const
  have pull : ∀ᵐ x ∂V, r (ι x) = f x / J₀ x := by
    filter_upwards [hj] with x hx
    change max ((s ∘ ι) x) 0 = _
    rw [e, Pi.div_apply, max_eq_left (div_pos (pf x) hx).le]
  have hv : HasHigherDensity ((adaptedVolume h m).map ι) θ :=
    HasHigherDensity.of_resolution emb.measurable mf mj mr (fun _ => le_max_right _ _)
      hp hb (ae_of_all _ pf) hj af aj rfl he pull
  exact ⟨hv, terminal_mass_density ι emb h k m U β σ hin hv⟩


end MMPCheck
end
