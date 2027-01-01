/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchwarzReaction
import OriginalDiscSchwarzEnergySources

/-! # A bound for the Schwarz field on closed proper slabs -/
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
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Control the same Schwarz field on the closed slab [s,b].
Start the parabolic comparison at a strictly earlier time a.
The potential has its given positive restart p before a. -/
def nativeDiscSchwarzBoundContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (h : SmoothRiemannianMetric II M) (R : M → ℝ) (B χ : Form E M 2)
    (T p a s b r V H N K : ℝ) (f v : ℝ → C^∞⟮II, M; ℝ⟯) (Q : ℝ → M → ℝ)
    (L : C^∞⟮II, M; ℝ⟯),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let W := fun t x => Real.log (1 + Q t x)
    0 < p → p < a → a < s → s ≤ b → b < T → 0 < r → 0 ≤ H → 0 ≤ N →
    nativeDiscAffineClockPath h f g R B χ T → nativeAffinePotentialPath S p T f v →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    exceptionalSlabBounds S a (b - a) L →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun z : ℝ × M => W z.1 z.2)
      (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Icc a b, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧ Continuous (Q t) ∧
      ∀ x, -K ≤ S.scalar t x ∧ Q t x ≤ H * Real.exp (N * L x) ∧ 0 ≤ Q t x ∧
        deriv (fun u => W u x) t - laplacian (LeviCivita (g t)) (g t) (W t) x ≤ 8 * Q t x ∧
        ΔG (g t) (f t) x + (1 - t / T) * r * (4 * Q t x) ≤ (Module.finrank ℝ E : ℝ)) →
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ t ∈ Icc s b, ∀ x, Q t x ≤ Z

/-- Fix the same coefficient in all three estimates. The loss
near the initial time is paid by the positive delay s − a. -/
theorem native_disc_schwarz_bound {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscSchwarzBoundContract S := by
  intro hS h R B χ T p a s b r V H N K f v Q L g μ W hp hpa has hsb hb hr hH hN
    path ha hg hL hw hdata
  have hab := has.trans_le hsb
  have hpb := hpa.trans hab
  have hj : Icc a b ⊆ Ioo p T := fun _ ht => ⟨hpa.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨hreg, _, hf, hd, _, _, ⟨U, hU, hval⟩, hv⟩ := ha
  obtain ⟨V₁, hV₁, hv₁⟩ := hv b ⟨hpb, hb⟩
  have hf' := (hf f (by simp)).2
  have hw' := hw.mono (Set.prod_mono (Ioo_subset_Ioo hp.le le_rfl) Subset.rfl)
  have hu (t) (ht : t ∈ Icc a b) := hval t ⟨(hj ht).1.le, (hj ht).2⟩
  let c := 4 * (1 - b / T) * r
  obtain ⟨hc, hm⟩ := native_disc_schwarz_moment h f g R B χ T path hg Q a b r U V
    (hp.trans hpa) hab.le hb hr hU (by
      intro t ht
      obtain ⟨hμ, hV, hq, hx⟩ := hdata t ht
      exact ⟨hμ, hV, hq, fun x => ⟨hu t ht x, (hx x).2.2.1, (hx x).2.2.2.2⟩⟩)
  obtain ⟨A, C, lam, Y, hA, hC, hlam, hY, he, hP⟩ :=
    native_disc_schwarz_reaction S (Ioo p T) a b c U V₁ f v Q isOpen_Ioo hj hc hU hV₁ hf' hw' (by
      intro t ht x
      obtain ⟨_, _, hn, he, hΔ⟩ := (hdata t ht).2.2.2 x
      refine ⟨hu t ht x, (abs_le.mp (hv₁ t ⟨(hj ht).1.le, ht.2⟩ x)).1, hd t (hj ht) x,
        hn, he, ?_⟩
      have hsub := mul_le_mul_of_nonneg_right
        (sub_le_sub_left (div_le_div_of_nonneg_right ht.2 (hp.trans (hpb.trans hb)).le) 1)
        (mul_nonneg hr.le hn)
      unfold c
      linarith only [hsub, hΔ])
  let P := Real.log (1 + H) + N + 2 * A * U + 1
  have hP' : 0 ≤ P := by
    have hl := Real.log_nonneg (show 1 ≤ 1 + H by linarith only [hH])
    unfold P
    positivity
  let M₃ := SchwarzPotential.momentConstant A U V (2 * (Module.finrank ℝ E : ℝ) * V / c)
  let Z := max (Real.exp 1 * (b - a)) ((1 + C * (b - a)) / lam)
  have hZ : 0 < Z := (mul_pos (Real.exp_pos 1) (sub_pos.mpr hab)).trans_le (le_max_left _ _)
  have hcomp := native_disc_absorption S hS (Ioo p T) a b K P C lam M₃
    isOpen_Ioo hreg hab hj hP' hC hlam (fun t ht x => ((hdata t ht).2.2.2 x).1)
    L hL Y hY (by
      intro t ht x
      obtain ⟨_, hgr, hn, _⟩ := (hdata t ht).2.2.2 x
      rw [he t (hj ht)]
      exact ⟨SchwarzPotential.one_le_schwarz hn hA.le (abs_le.mp (hu t ht x)).2,
        SchwarzPotential.log_energy_growth hn hH hN (hL.1 x) hA.le hU (hu t ht x) hgr⟩)
    hP (by
      intro t ht
      simp_rw [he t (hj ht)]
      exact (hm t ht).2.2 A hA.le)
  refine ⟨Z / (s - a), div_nonneg hZ.le (sub_nonneg.mpr has.le), ?_⟩
  intro t ht x
  have ht' : t ∈ Ioc a b := ⟨has.trans_le ht.1, ht.2⟩
  have ht₀ := Ioc_subset_Icc_self ht'
  have hq := ((hdata t ht₀).2.2.2 x).2.2.1
  have hh : Y t x ≤ Real.log (Z / (t - a)) := hcomp t ht' x
  rw [he t (hj ht₀)] at hh
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (hu t ht₀ x)).2 hA.le
  have hlog : Real.log (1 + Q t x) ≤ Real.log (Z / (t - a)) := by
    dsimp only at hh
    linarith only [hh, hmul]
  have hle := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < 1 + Q t x),
    Real.exp_log (div_pos hZ (sub_pos.mpr ht'.1))] at hle
  exact (show Q t x ≤ Z / (t - a) by linarith only [hle]).trans
    (div_le_div_of_nonneg_left hZ.le (sub_pos.mpr has) (sub_le_sub_right ht.1 a))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_schwarz_bound))

end DifferentialGeometry.PDE.RicciFlow
end
