/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerForcing
import OriginalJetPrecompositionSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Log density and forcing on the actual enlarged charts -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

open scoped Matrix.Norms.Elementwise
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- Use the ratio in the h-units of the Poisson construction.
Each log density is taken in the same fixed real chart basis. -/
def nativeChartForcingContract (h : DifferentialForm II M 2) (e : Frame) : Prop :=
  IsReal11 h → (∀ y, PosAt h y) →
  ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (3 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    let W := fun (η : DifferentialForm II M 2) (i : Fin N) (z : E) =>
      Matrix.of fun j k => DifferentialForm.chartPullback (c i) η z ![e j, Complex.I • e k]
    ∀ β S : ℝ, 0 < β → 0 < S → ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : DifferentialForm II M 2,
      IsReal11 Ω → (∀ y, PosAt Ω y) →
      let G := volumeRatio Ω h
      (∀ y, β ≤ G y) → nativeCoverJets U p G S →
      ∀ i, let L := fun z => Real.log (Real.sqrt (W Ω i z).det)
      nativeJetBound (V i) C 3 L ∧ ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        nativeJetBound (V i) (C + C) 1 (nativeKahlerForcing L v w)

open private jet_zero jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts
open private chart_frames chart_gram_eq chart_matrix_smooth from OriginalBallAtlasSources
open private gram_density gram_positive from OriginalGramFrameSources

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nontrivial E] in
/-- Convert the current density to the chart value before
differentiation. The reference contribution is fixed and smooth. -/
theorem native_chart_forcing (h : DifferentialForm II M 2) (e : Frame) :
    nativeChartForcingContract h e := by
  intro hh hhp N x r c U V p hr hcov W β S hβ hs
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hu (i) : IsOpen (V i) := Metric.isOpen_ball
  have hk (i) : IsCompact (closure (V i)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hsub (i) : closure (V i) ⊆ (c i).target :=
    Metric.closure_ball_subset_closedBall.trans (hr i).2
  choose b hfr using fun i => chart_frames (x i) e
  have hpos (η : DifferentialForm II M 2) (ht : IsReal11 η) (htp : ∀ y, PosAt η y)
      (i) (z) (hz : z ∈ closure (V i)) : 0 < (W η i z).det := by
    have he := chart_gram_eq (x i) e (b i) (hfr i) η z (hsub i hz)
    dsimp only [W, c]
    rw [← he]
    exact (gram_positive η ht _ (htp _) (b i z)).det_pos
  let A := fun i z => Real.log (Real.sqrt (W h i z).det)
  have ha (i) (z) (hz : z ∈ closure (V i)) : ContDiffAt ℝ ∞ (A i) z := by
    have hd : ContDiffAt ℝ ∞ (fun w => (W h i w).det) z :=
      Matrix.contDiff_det.contDiffAt.comp z (chart_matrix_smooth (x i) e h z (hsub i hz))
    have hp := hpos h hh hhp i z hz
    exact (Real.contDiffAt_log.mpr (Real.sqrt_pos.mpr hp).ne').comp z (hd.sqrt hp.ne')
  obtain ⟨D, hd, hD⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (native_compact_jets 3 V A hu hk ha)).exists
  obtain ⟨R, hR, hjet⟩ := native_cover_enlarge x r hr hcov S hs.le
  obtain ⟨B, hb, hB⟩ := native_jet_composition E ℝ 3 (Icc β R) Real.log R isCompact_Icc
    (fun _ hz => Real.contDiffAt_log.mpr (hβ.trans_le hz.1).ne') hR
  refine ⟨B + D, add_nonneg hb hd, ?_⟩
  intro Ω ho hop G hfloor hj i L
  have hG := hjet G hj i
  have hm : MapsTo (G ∘ p i) (V i) (Icc β R) := by
    intro z hz
    have hs' := (jet_zero hG).2.1 z hz
    rw [Real.norm_eq_abs] at hs'
    exact ⟨hfloor _, (le_abs_self _).trans hs'⟩
  have hl : nativeJetBound (V i) (B + D) 3 L := by
    refine jet_congr (hu i) (jet_plus (hu i) (hB _ (hu i) _ hm hG) (hD i)) ?_
    intro z hz
    have h₁ := hpos Ω ho hop i z (subset_closure hz)
    have h₂ := hpos h hh hhp i z (subset_closure hz)
    have h₃ : G (p i z) = Real.sqrt ((W Ω i z).det / (W h i z).det) := by
      have ht := hsub i (subset_closure hz)
      dsimp only [W, c]
      rw [← chart_gram_eq (x i) e (b i) (hfr i) Ω z ht,
        ← chart_gram_eq (x i) e (b i) (hfr i) h z ht]
      exact gram_density h Ω (p i z) (b i z)
    change Real.log (G (p i z)) + Real.log (Real.sqrt (W h i z).det) =
      Real.log (Real.sqrt (W Ω i z).det)
    rw [h₃, Real.sqrt_div h₁.le, Real.log_div (Real.sqrt_pos.mpr h₁).ne'
      (Real.sqrt_pos.mpr h₂).ne', sub_add_cancel]
  exact ⟨hl, native_forcing_bound E _ _ _ (hu i) hl⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_forcing))

end DifferentialGeometry.PDE.RicciFlow
end
