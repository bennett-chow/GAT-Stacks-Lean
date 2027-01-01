/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeContinuousHeatTrace
import OriginalFrozenPotentialSources

/-! # Proper scalar operators from continuous heat -/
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

/-- The same proper heat on every bounded continuous datum yields all
algebraic and restart identities, including those for the frozen trials. -/
def nativeProperHeatOperatorsContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) →
    (∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ,
      nativeContinuousHeat S s T (fun t x => P s t f x) ∧ P s s f = f) →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingHeat S s b T P) ∧
    (∀ s ∈ Ico a T, ∀ w ∈ Ioo s T, ∀ t ∈ Ioo w T, ∀ f, P w t (P s w f) = P s t f) ∧
    ∀ s ∈ Ico a T, ∀ t ∈ Ico s T, ∀ x : M,
      ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f, L f = P s t f x) ∧ L 1 = 1 ∧
        (∀ f : M →ᵇ ℝ, (∀ y, 0 ≤ f y) → 0 ≤ L f) ∧ ∀ f, |L f| ≤ ‖f‖

variable {D : RealTimeInterval} {s T : ℝ}

private lemma ordered_heat (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    {U V} (hu : nativeContinuousHeat S s T U) (hv : nativeContinuousHeat S s T V) :
    (∀ x, U s x ≤ V s x) → ∀ t ∈ Ico s T, ∀ x, U t x ≤ V t x :=
  ((native_continuous_heat_trace S hS s T hg).2 U hu).2.2 V hv |>.2

private lemma same_heat (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    {U V} (hu : nativeContinuousHeat S s T U) (hv : nativeContinuousHeat S s T V)
    (he : ∀ x, U s x = V s x) (t : ℝ) (ht : t ∈ Ico s T) (x : M) :
    U t x = V t x :=
  le_antisymm (ordered_heat S hS hg hu hv (fun y => (he y).le) t ht x)
    (ordered_heat S hS hg hv hu (fun y => (he y).ge) t ht x)

private lemma heat_functional (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    (Q : ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (hp : ∀ f : M →ᵇ ℝ,
      nativeContinuousHeat S s T (fun t x => Q t f x) ∧ Q s f = f)
    (t : ℝ) (ht : t ∈ Ico s T) (x : M) :
    ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f, L f = Q t f x) ∧ L 1 = 1 ∧
      (∀ f : M →ᵇ ℝ, (∀ y, 0 ≤ f y) → 0 ≤ L f) ∧ ∀ f, |L f| ≤ ‖f‖ := by
  have hc := native_continuous_heat_trace S hS s T hg
  have hA (f g : M →ᵇ ℝ) (c : ℝ) : Q t (f + c • g) x = Q t f x + c * Q t g x := by
    have hlin := ((hc.2 _ (hp f).1).2.2 _ (hp g).1).1 c
    refine same_heat S hS hg (hp _).1 hlin ?_ t ht x
    intro y
    rw [(hp _).2, (hp f).2, (hp g).2]
    rfl
  have hconst (c : ℝ) (f : M →ᵇ ℝ) (hf : ∀ y, f y = c) : Q t f x = c := by
    refine same_heat S hS hg (hp f).1 (hc.1 c) ?_ t ht x
    intro y
    rw [(hp f).2]
    exact hf y
  let L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => Q t f x
      map_add' := fun f g => by simpa using hA f g 1
      map_smul' := fun c f => by
        simpa [hconst 0 0 (fun _ => rfl)] using hA 0 f c }
  refine ⟨L, fun _ => rfl, hconst 1 1 (fun _ => rfl), ?_, ?_⟩
  · intro f hf
    exact ordered_heat S hS hg (hc.1 0) (hp f).1
      (fun y => by simpa only [(hp f).2] using hf y) t ht x
  intro f
  refine abs_le.mpr ⟨ordered_heat S hS hg (hc.1 (-‖f‖)) (hp f).1 ?_ t ht x,
    ordered_heat S hS hg (hp f).1 (hc.1 ‖f‖) ?_ t ht x⟩
  · intro y
    rw [(hp f).2]
    exact f.neg_norm_le_apply y
  intro y
  rw [(hp f).2]
  exact f.apply_le_norm y

/-- Uniqueness at a proper intermediate clock and order at the original one. -/
theorem native_proper_heat_operators (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativeProperHeatOperatorsContract S a T P := by
  intro hS hg hp
  refine ⟨?_, ?_, fun s hs => heat_functional S hS (hg s hs) (P s) (hp s hs)⟩
  · intro s hs b hb w hw f h hh
    have hw' : w ∈ Ico a T := ⟨hs.1.trans hw.1, hw.2.trans hb.2⟩
    obtain ⟨hu, he⟩ := hp w hw' f
    have hstart (y : M) : P w w f y = h y := by rw [he, hh y]
    obtain ⟨u, hum, hue⟩ :=
      ((native_continuous_heat_trace S hS w T (hg w hw')).2 _ hu).2.1 h hstart
    have hm : Icc w b ⊆ Ico w T := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
    obtain ⟨C, hC⟩ := hu.2.2 b ⟨hw.2, hb.2⟩
    refine ⟨u, hum, ?_, fun y => (hue w ⟨le_rfl, hw'.2⟩ y).trans (hstart y),
      fun t ht => hue t (hm (Ioc_subset_Icc_self ht)), C, ?_⟩
    · exact (hu.1.mono (prod_mono_left hm)).congr fun p h' => hue _ (hm h'.1) _
    intro t ht y
    rw [hue t (hm (Ioc_subset_Icc_self ht))]
    exact hC t ht y
  intro s hs w hw t ht f
  have hw' : w ∈ Ico a T := ⟨hs.1.trans hw.1.le, hw.2⟩
  have hrest := ((native_continuous_heat_trace S hS s T (hg s hs)).2 _
    (hp s hs f).1).1 w ⟨hw.1.le, hw.2⟩
  ext x
  exact same_heat S hS (hg w hw') (hp w hw' (P s w f)).1 hrest
    (fun y => congrArg (fun z : M →ᵇ ℝ => z y) (hp w hw' _).2) t ⟨ht.1.le, ht.2⟩ x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_proper_heat_operators))

end DifferentialGeometry.PDE.RicciFlow
end
