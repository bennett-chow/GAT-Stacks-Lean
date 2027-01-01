/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointSlices
import OriginalFluxIntegrationSources

/-! # Interior gradient integrability for the actual weighted adjoint -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- One field carries the local equation, physical endpoint action and
the spatial gradient integrability at almost every interior time. -/
def nativeFisherAdjointSlicesContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B K₀ d : ℝ) (ρ : ℝ → Sc), Ioo a T ⊆ D.regular →
    nativeFisherFamily S a T B K₀ d ρ →
    let g := S.family.metric
    ∀ b c : ℝ, a < b → b < c → c < T →
    ∀ Z : ∀ x : M, TangentSpace I x,
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M (g c), (g c).inner x (Z x) (Z x) ≤ 1) →
      ∃ W, nativeAdjointDynamics g ρ b c Z W ∧ nativeExactPairRate g c (c - b) W ∧
        nativeAdjointEnergySlices g ρ b c W

/-- Project the spatial action and terminal pairing from the same
ambient representative. Restrict only the regular time interval. -/
theorem native_fisher_adjoint_slices {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeFisherAdjointSlicesContract S := by
  intro hS a T B K₀ d ρ hr hf g b c hb hbc hc Z hz hu
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo a T
      regular_subset := hr.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
  have hreg (r) (h : r ∈ Icc (0 : ℝ) (c - b)) : c - r ∈ D'.regular :=
    ⟨hb.trans_le (le_sub_comm.mpr h.2), (sub_le_self c h.1).trans_lt hc⟩
  have hp (t) (h : t ∈ D'.regular) (x) := ((hf.2.1 t h).2 x).1.1
  have hd (t) (h : t ∈ D'.regular) (x) := ((hf.2.1 t h).2 x).2
  have hmass := (hf.2.1 c ⟨hb.trans hbc, hc⟩).1
  have hi : Integrable (ρ c) (riemannianVolumeMeasure I M (g c)) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hmass)
  obtain ⟨ht, hw, h⟩ := MovingForcingConsumers.original_unit_sources_terminal_pairing
    S' hS' ρ hf.1 hp hd (isCompact_empty : IsCompact (∅ : Set M)) ⊥ (by simp)
    (sub_pos.mpr hbc) hreg hi hmass.le
  -- Project past the 57 chart and forcing clauses to the original global witnesses.
  have hchartData := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ha := hchartData.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hchart, _, _, _, _, hambient, haction, hphysical, hterminal⟩ := ha
  let z : {Y : (∀ x : M, TangentSpace I x) //
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Y x⟩ : TangentBundle I M)) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M (g c), (g c).inner x (Y x) (Y x) ≤ 1} := ⟨Z, hz, hu⟩
  let W := (hambient z).choose
  have hy := (hambient z).choose_spec
  have he := native_density_control S' ρ c (c - b) hreg hp hd W hy.2.2.1 hy.2.2.2
  refine ⟨W, ⟨hy.1, hy.2.2.1, ?_, ?_⟩, he.1, ?_⟩
  · intro V _ β hβ hβc
    exact (hterminal V z β hβ hβc).2.2
  · intro s hs m
    have hsc : s ∈ Ioo (c - (c - b)) c := by rwa [sub_sub_cancel]
    have ha' := hphysical z s hsc
    exact ⟨fun x => (he.2 s hsc x).1, ha'.1, ha'.2.2⟩
  · exact native_adjoint_slices g ρ b c W (haction.choose_spec.choose_spec z).2.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fisher_adjoint_slices))

end DifferentialGeometry.PDE.RicciFlow
end
