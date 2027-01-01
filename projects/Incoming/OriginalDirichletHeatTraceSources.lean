/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletHeatTrace
import OriginalHeatSquareTraceSources

/-! # Bounded heat from continuous data on each relatively compact open domain -/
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Neither boundary smoothness nor compatibility of f with a zero boundary value
at time s is required. The solution retains its variational witnesses. -/
def nativeDirichletHeatTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s c : ℝ) (h : s < c), Icc s c ⊆ D.regular →
    ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let μ := riemannianVolumeMeasure I W (SW.family.metric c)
    let hT := sub_pos.mpr h
    ∀ (f : W → ℝ) (B : ℝ), Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    ∃ U, nativeContinuousHeat SW s c U ∧ U s = f ∧
      (∀ r ∈ Ico s c, ∀ x, |U r x| ≤ B) ∧
      ∃ (F : NativeSlabEvolution (c := c) SW hT), ∃ Y u w,
        nativeForwardHeatPath SW hT F Y u ∧ nativeForwardBalance SW hT F Y u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        (u ⟨0, le_rfl, hT.le⟩ : W → ℝ) =ᵐ[μ] f ∧
        ∀ r ∈ Ioo 0 (c - s), ∀ x, U (s + r) x = w r x

variable {D : RealTimeInterval}

/-- The bounded classical path in the domain has the original continuous datum.
Its prescribed initial value is recovered without compatibility at the corner. -/
theorem native_dirichlet_heat_trace (S : SolutionOn (I := I) (M := M) D) :
    nativeDirichletHeatTraceContract S := by
  intro hS s c h hr W hW _σ SW μ hT f B hf hB hb
  have hr' : Icc (c - (c - s)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  obtain ⟨F, _, _, _, _, _, hpath⟩ :=
    native_dirichlet_classical_heat S hS c _ hT hr' W hW
  let ν := riemannianVolumeMeasure I M (S.family.metric c)
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let : IsFiniteMeasure μ := ⟨by
    have he : (Measure.map (Subtype.val : W → M) μ) univ = μ univ :=
      Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ
    have hm : Measure.map (Subtype.val : W → M) μ = ν.restrict (W : Set M) :=
      map_riemannianVolumeMeasure_restrictOpen (S.family.metric c) W
    rw [← he, hm, Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hW.measure_lt_top⟩
  have hi : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  obtain ⟨Y, u, w, hp, he, hw, hd, h0, _, _, hbound⟩ := hpath (hi.toLp f)
  have hz : (u ⟨0, le_rfl, hT.le⟩ : W → ℝ) =ᵐ[μ] f := by
    rw [h0]
    exact hi.coeFn_toLp
  have hf' : ∀ᵐ x ∂μ, |hi.toLp f x| ≤ B := hi.coeFn_toLp.mono fun x hx => hx.symm ▸ hb x
  have hcomp : nativeHeatComparisonPath SW c (c - s) B w := by
    refine ⟨hw.1, fun r h' => ⟨(hw.2 r h').1, fun x => ⟨?_, hd r h' x⟩⟩⟩
    exact (hbound B hB hf' ⟨r, h'.1.le, h'.2.le⟩).2.2 h' x
  have hSW := isSolutionOn_restrictOpen S hS W
  obtain ⟨v, hv, hsq, hev⟩ := native_elapsed_heat_trace SW hSW s c h hr f B w u hf
    hcomp he.1 hz (fun r h' => (hw.2 r h').2.1)
  have hcap (t : ℝ) (ht : t ∈ Ioo s c) (x : W) : |v t x| ≤ B := by
    rw [hev t ht x]
    exact ((hcomp.2 _ ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 _⟩).2 x).1
  obtain ⟨U, hU, hu, hu'⟩ :=
    native_heat_square_continuity SW hSW s c h (Ico_subset_Icc_self.trans hr) f v hf hv hsq
      (fun b h' => ⟨B, fun t ht => hcap t ⟨ht.1, ht.2.trans_lt h'.2⟩⟩)
  refine ⟨U, hU, hu, ?_, F, Y, u, w, hp, he, hw, hz, ?_⟩
  · intro r h' x
    rcases h'.1.eq_or_lt with h₁ | h₁
    · rw [← h₁, hu]
      exact hb x
    rw [hu' r ⟨h₁, h'.2⟩ x]
    exact hcap r ⟨h₁, h'.2⟩ x
  intro r h' x
  have ht : s + r ∈ Ioo s c := ⟨lt_add_of_pos_right _ h'.1, by linarith [h'.2]⟩
  rw [hu' (s + r) ht x, hev _ ht x, add_sub_cancel_left]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_dirichlet_heat_trace))

end DifferentialGeometry.PDE.RicciFlow
end
