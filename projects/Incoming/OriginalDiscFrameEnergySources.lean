/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrameEnergy
import OriginalDiscNormalEnergySources

/-! # Reference comparison in an adapted chart -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- A uniform bound for the original top-form ratio in one
adapted chart. The reference stays positive across the divisor. -/
def nativeDiscChartEnergyContract (L : Sc) : Prop :=
  ∀ B Θ : Form E M 2, IsClosedReal11 B → (∀ p v, v ≠ 0 → 0 < B p ![v, J p v]) →
  ∀ (n : ℕ) (F : Semipositive.Field (n + 1)) (r : ℝ), 0 < r →
    let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * r), Metric.isOpen_ball⟩
    SemipositiveGeometry Ω F → ∀ g : LocalMetric (n + 1) Ω, Kahler.Hermitian g →
    ∀ (s : Finset (Fin (n + 2))) (u : Model (n + 2) → ℝ), ContDiffOn ℝ ∞ u Ω →
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * r), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear (swappedField F i x))).rank ≤ n) →
      ∃ K : ℝ, And (0 < K) (∀ x ∈ Metric.closedBall (0 : Model (n + 2)) r,
        (∀ i ∈ s, coord n i x ≠ 0) →
        ∀ (p : M) (e : Model (n + 2) →L[ℝ] TangentSpace II p),
          (∀ v, e (complexJ (n + 2) v) = J p (e v)) →
          (B p).compContinuousLinearMap e = Kahler.fundamentalForm g x →
          (Θ p).compContinuousLinearMap e = fieldForm F x →
          (∀ v, mvfderiv II L p (e v) = fderiv ℝ (fun y => u y + totalLog n s y) x v) →
          let Q := differentialWedge L (manifoldDc J L L.contMDiff)
          let R : Form E M ((n + 2) * 2) := castForm (by omega)
            (wedge (formWedgePow Θ (n + 1)) Q)
          let P : Form E M ((n + 2) * 2) := castForm (by omega) (formWedgePow B (n + 2))
          ∀ b : Module.Basis (Fin ((n + 2) * 2)) ℝ E, IsComplexOriented b →
            let v := fun i => (b i : TangentSpace II p)
            R p v ≤ K * P p v)

private lemma divide_density {d d₀ P R A U : ℝ} (hd : 0 < d₀) (hle : d₀ ≤ d)
    (hp : 0 ≤ P) (ha : 0 < A) (hu : U ≤ A) (he : d * R = U * P) : R ≤ A / d₀ * P := by
  rw [div_mul_eq_mul_div₀]
  apply le_div_iff₀ hd |>.mpr
  by_cases hr : 0 ≤ R
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hle hr).trans
      (he.le.trans (mul_le_mul_of_nonneg_right hu hp))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) hd.le).trans (mul_nonneg ha.le hp)

/-- Minimize only the reference density, including over
the hyperplanes. No inverse of the endpoint field occurs. -/
theorem native_disc_chart_energy (L : Sc) : nativeDiscChartEnergyContract L := by
  intro B Θ hc hp n F r hr Ω hF g hg s u hu hRank
  obtain ⟨A, ha, hA⟩ := native_disc_crossing_energy n F r hr hF s u hu hRank
  let K := Metric.closedBall (0 : Model (n + 2)) r
  have hi : K ⊆ (Ω : Set (Model (n + 2))) :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne ((Kahler.continuousOn_density hg).mono hi)
  let c := 2 * ((n + 2).factorial : ℝ)
  have hc' : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < c * Kahler.density g y := mul_pos hc' (Kahler.density_pos g (hi hy))
  refine ⟨A / (c * Kahler.density g y), div_pos ha hd, ?_⟩
  intro x hx hcoord p e he hB hΘ hf Q R P b hb v
  obtain ⟨hpos, heq⟩ := native_disc_frame_energy L B Θ hc hp (n + 1) Ω g hg F
    (fun z => u z + totalLog n s z) x (hi hx) p e he hB hΘ hf b hb
  exact divide_density hd (mul_le_mul_of_nonneg_left (hmin hx) hc'.le)
    hpos ha (hA x hx hcoord) heq

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_chart_energy))

end DifferentialGeometry.PDE.RicciFlow
end
