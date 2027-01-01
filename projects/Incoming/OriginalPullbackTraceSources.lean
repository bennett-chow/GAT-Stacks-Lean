/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePullbackTrace
import OriginalCircleQuadraticSources

/-! # The measurable chart trace -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Bundle Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Set each squared velocity to zero off the regular chart.
No compatibility or regularity of the extension of F is needed there. -/
def nativeRegularTraceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (F : E → W) (S : Set E), IsOpen S →
    (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x) →
    let H := fun x d =>
      let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
      h.inner (F x) Y Y
    let L := fun i => S.indicator (fun x => H x (b i))
    let T := fun x => ∑ i, L i x
    (∀ i, Measurable (L i) ∧ ContinuousOn (L i) S ∧ ∀ x, 0 ≤ L i x) ∧
    Measurable T ∧ ContinuousOn T S ∧ (∀ x, 0 ≤ T x) ∧
    ∀ x ∈ S, ∀ d : E, H x d ≤ ‖d‖ ^ 2 * T x

/-- The constant basis sections push forward continuously on S.
Evaluate the given smooth metric on those same sections before
extension. No continuity at a deleted point is asserted. -/
theorem native_regular_trace : nativeRegularTraceContract := by
  classical
  intro E _ _ _ _ ι _ b V _ _ W _ _ _ h F S hS hF H L T
  have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F S :=
    fun x hx => (hF x hx).contMDiffWithinAt
  have hc (d : E) : ContinuousOn (fun x => H x d) S := by
    let Y := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
    have hd : Continuous (fun x : E =>
        (TotalSpace.mk' E x d : TangentBundle 𝓘(ℝ, E) E)) :=
      ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : E => d)).mpr
        (contDiff_const (n := 0))).continuous
    have hy : ContinuousOn (fun x => TotalSpace.mk' V (F x) (Y x)) S := by
      refine ((hf.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn).comp
        hd.continuousOn (fun x hx => hx)).congr ?_
      intro x hx
      change TotalSpace.mk' V (F x) (Y x) =
        TotalSpace.mk' V (F x) (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, V) F S x d)
      rw [mfderivWithin_of_mem_nhds (hS.mem_nhds hx)]
    have he : ContinuousOn (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial W ℝ)
        (F x) (h.inner (F x) (Y x) (Y x))) S :=
      (h.contMDiff.continuous.comp_continuousOn hf.continuousOn).clm_bundle_apply₂
        (F₁ := V) (F₂ := V) hy hy
    intro x hx
    have hcx := he x hx
    rw [FiberBundle.continuousWithinAt_totalSpace] at hcx
    exact hcx.2
  have hl (i : ι) : Measurable (L i) ∧ ContinuousOn (L i) S ∧ ∀ x, 0 ≤ L i x := by
    have hi := hc (b i)
    refine ⟨hi.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hS.measurableSet,
      hi.congr (fun x hx => indicator_of_mem hx _), ?_⟩
    intro x
    by_cases hx : x ∈ S
    · unfold L
      rw [indicator_of_mem hx]
      let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x (b i)
      change 0 ≤ h.inner (F x) Y Y
      rcases eq_or_ne Y 0 with hY | hY
      · simp [hY]
      exact (h.pos _ _ hY).le
    · exact (indicator_of_notMem hx _).ge
  refine ⟨hl, Finset.measurable_sum _ (fun i _ => (hl i).1),
    continuousOn_finsetSum _ (fun i _ => (hl i).2.1),
    fun x => Finset.sum_nonneg (fun i _ => (hl i).2.2 x), ?_⟩
  intro x hx d
  unfold T L
  simp only [indicator_of_mem hx]
  exact native_pullback_trace b h (F x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x).toLinearMap d

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_trace))

end DifferentialGeometry.PDE.RicciFlow
end
