/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSquareTrace

/-! # A physical initial square trace from a fixed Hilbert space path -/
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

/-- Reindex the actual elapsed solution, retaining the trace locally in the moving measure. -/
def nativeElapsedHeatTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s c : ℝ) (h : s < c), Icc s c ⊆ D.regular →
    let μ := riemannianVolumeMeasure I M (S.family.metric c)
    ∀ (f : M → ℝ) (B : ℝ) (w : ℝ → M → ℝ) (u : Icc (0 : ℝ) (c - s) → Lp ℝ 2 μ),
      Continuous f → nativeHeatComparisonPath S c (c - s) B w → Continuous u →
      (u ⟨0, le_rfl, sub_nonneg.mpr h.le⟩ : M → ℝ) =ᵐ[μ] f →
      (∀ r ∈ Ioo 0 (c - s), w r =ᵐ[μ] u (projIcc 0 (c - s) (sub_nonneg.mpr h.le) r)) →
      ∃ v, nativeInteriorHeat S s c v ∧ nativeInitialSquare S s f v ∧
        ∀ t ∈ Ioo s c, ∀ x, v t x = w (t - s) x

open DifferentialGeometry.Geometry.Connection
open private local_trace from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatCutCost
local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

/-- Use the same projected elapsed path in the trace and on every interior slice. -/
theorem native_elapsed_heat_trace (S : SolutionOn (I := I) (M := M) D) :
    nativeElapsedHeatTraceContract S := by
  classical
  intro hS s c h hr μ f B w u hf hw hu hz he
  have ht (t : ℝ) (h' : t ∈ Ioo s c) : t - s ∈ Ioo 0 (c - s) :=
    ⟨sub_pos.mpr h'.1, sub_lt_sub_right h'.2 _⟩
  let v : ℝ → Sc := fun t =>
    if h' : t ∈ Ioo s c then ⟨w (t - s), (hw.2 _ (ht t h')).1⟩ else 0
  have hv (t : ℝ) (h' : t ∈ Ioo s c) : ⇑(v t) = w (t - s) := by
    have e : v t = ⟨w (t - s), (hw.2 _ (ht t h')).1⟩ := dite_eq_left h'
    rw [e]
    rfl
  refine ⟨v, ⟨?_, ?_⟩, ?_, fun t h' x => congrFun (hv t h') x⟩
  · have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1 - s, p.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    have hm : MapsTo (fun p : ℝ × M => (p.1 - s, p.2))
        (Ioo s c ×ˢ univ) (Ioo 0 (c - s) ×ˢ univ) := fun _ p => ⟨ht _ p.1, p.2⟩
    exact (hw.1.comp hrev.contMDiffOn hm).congr fun p hp => congrFun (hv _ hp.1) _
  · intro t h' x
    have h₁ := ((hw.2 _ (ht t h')).2 x).2
    have h₂ := h₁.scomp t ((hasDerivAt_id' t).sub_const s)
    have hl : laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (v t) x =
        ΔG (S.family.metric t) (v t) x := laplacian_levi_eq _ (v t).contMDiff x
    rw [← hl, hv t h']
    refine HasDerivAt.congr_of_eventuallyEq ?_ (show (fun r => v r x) =ᶠ[𝓝 t]
      (fun r => w (r - s) x) from
      (isOpen_Ioo.eventually_mem h').mono fun r h'' => congrFun (hv r h'') _)
    simp only [Function.comp_def, one_smul, sub_sub_cancel, add_sub_cancel] at h₂
    exact h₂
  intro χ hs hp
  have hc : ContinuousOn (fun p : ℝ × M => f p.2) (Ico 0 (c - s) ×ˢ univ) :=
    (hf.comp continuous_snd).continuousOn
  have hlim := local_trace S hS (sub_pos.mpr h) (add_sub_cancel s c) hr
    (w := w) (v := fun _ => f) (fun t h' => (hw.2 t h').1.continuous) hc χ hs hp u hu hz he
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT h] with t h'
  rw [hv t h']

end DifferentialGeometry.PDE.RicciFlow
end
