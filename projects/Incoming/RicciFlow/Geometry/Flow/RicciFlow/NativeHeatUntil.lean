/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatIntrinsicGluing

/-! # Coherent scalar heat up to the open terminal time -/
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

/-- Extend proper solutions by comparison, preserving the original common bound. -/
def nativeHeatUntilContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, s < T → (∀ b ∈ Ioo s T, nativeForcingSlab S s b T) →
    ∀ (f : M → ℝ) (B : ℝ),
    (∀ c ∈ Ioo s T, ∃ U, nativeContinuousHeat S s c U ∧ U s = f ∧
      ∀ t ∈ Ico s c, ∀ x, |U t x| ≤ B) →
    ∃ U, nativeContinuousHeat S s T U ∧ U s = f ∧
      (∀ t ∈ Ico s T, ∀ x, |U t x| ≤ B) ∧
      ∀ V, nativeContinuousHeat S s T V → V s = f → EqOn U V (Ico s T)

variable {D : RealTimeInterval}

omit [T2Space M] [SigmaCompactSpace M] in
private lemma heat_to_earlier (S : SolutionOn (I := I) (M := M) D)
    {s c b : ℝ} (h : c ≤ b) {w : ℝ → M → ℝ} (hw : nativeContinuousHeat S s b w) :
    nativeContinuousHeat S s c w := by
  obtain ⟨h₁, ⟨u, ⟨hu, hd⟩, he⟩, hb⟩ := hw
  have hsub : Ioo s c ⊆ Ioo s b := Ioo_subset_Ioo le_rfl h
  refine ⟨h₁.mono (prod_mono (Ico_subset_Ico le_rfl h) (Subset.refl _)),
    ⟨u, ⟨hu.mono (prod_mono hsub (Subset.refl _)), fun t ht => hd t (hsub ht)⟩,
      fun t ht => he t (hsub ht)⟩, fun t ht => hb t (hsub ht)⟩

private lemma heat_identify (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s T : ℝ} (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    {U V : ℝ → M → ℝ} (hu : nativeContinuousHeat S s T U)
    (hv : nativeContinuousHeat S s T V) (h : U s = V s) : EqOn U V (Ico s T) := by
  have hc := (native_continuous_heat_trace S hS s T hg).2
  intro t ht
  funext x
  exact le_antisymm (((hc U hu).2.2 V hv).2 (fun y => (congrFun h y).le) t ht x)
    (((hc V hv).2.2 U hu).2 (fun y => (congrFun h y).ge) t ht x)

private lemma heat_overlap (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s T : ℝ} (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T)
    {c d : ℝ} (hc : c < T) {U V : ℝ → M → ℝ}
    (hu : nativeContinuousHeat S s c U) (hv : nativeContinuousHeat S s d V)
    (h : U s = V s) : EqOn U V (Ico s (min c d)) := by
  refine heat_identify S hS ?_ (heat_to_earlier S (min_le_left _ _) hu)
    (heat_to_earlier S (min_le_right _ _) hv) h
  intro b hb
  have he := (min_le_left c d).trans hc.le
  have hf := hg b ⟨hb.1, hb.2.trans_le he⟩
  exact ⟨(Ico_subset_Ico le_rfl he).trans hf.1, hf.2⟩

/-- Proper solutions agree throughout their common interval. Use a later
proper endpoint locally at each time, including the initial trace. -/
theorem native_heat_until (S : SolutionOn (I := I) (M := M) D) :
    nativeHeatUntilContract S := by
  classical
  intro hS s T h hg f B hex
  choose! W hW h0 hB using hex
  choose! u hu he using fun c hc => (hW c hc).2.1
  choose! k hk hk' using fun t (ht : t < T) => exists_between ht
  have hkt (t) (ht : t ∈ Ico s T) : k t ∈ Ioo s T :=
    ⟨ht.1.trans_lt (hk t ht.2), hk' t ht.2⟩
  let U := fun t => W (k t) t
  let z := fun t => u (k t) t
  have hEq (c) (hc : c ∈ Ioo s T) : EqOn U (W c) (Ico s c) := by
    intro t ht
    have htT := ht.2.trans hc.2
    have hd := hkt t ⟨ht.1, htT⟩
    exact heat_overlap S hS hg hd.2 (hW _ hd) (hW c hc) ((h0 _ hd).trans (h0 c hc).symm)
      ⟨ht.1, lt_min (hk _ htT) ht.2⟩
  have hz (t) (ht : t ∈ Ioo s T) (x) : U t x = z t x :=
    he _ (hkt t ⟨ht.1.le, ht.2⟩) t ⟨ht.1, hk t ht.2⟩ x
  have hzEq (c) (hc : c ∈ Ioo s T) : EqOn z (u c) (Ioo s c) := by
    intro t ht
    ext x
    exact (hz t ⟨ht.1, ht.2.trans hc.2⟩ x).symm.trans
      ((congrFun (hEq c hc ⟨ht.1.le, ht.2⟩) x).trans (he c hc t ht x))
  have hU0 : U s = f := h0 _ (hkt s ⟨le_rfl, h⟩)
  have hUB (t) (ht : t ∈ Ico s T) : ∀ x, |U t x| ≤ B :=
    hB _ (hkt _ ht) t ⟨ht.1, hk _ ht.2⟩
  have hU : nativeContinuousHeat S s T U := by
    refine ⟨?_, ⟨z, ⟨?_, ?_⟩, hz⟩, fun b hb =>
      ⟨B, fun t ht => hUB t ⟨ht.1.le, ht.2.trans_lt hb.2⟩⟩⟩
    · apply continuousOn_of_locally_continuousOn
      intro p hp
      have hc := hkt p.1 hp.1
      refine ⟨Iio (k p.1) ×ˢ (univ : Set M), isOpen_Iio.prod isOpen_univ,
        ⟨hk _ hp.1.2, mem_univ _⟩, ?_⟩
      apply ContinuousOn.congr ((hW _ hc).1.mono ?_)
      · intro v hv
        exact congrFun (hEq _ hc ⟨hv.1.1.1, hv.2.1⟩) v.2
      · exact fun _ hv => ⟨⟨hv.1.1.1, hv.2.1⟩, hv.1.2⟩
    · apply contMDiffOn_of_locally_contMDiffOn
      intro p hp
      have hc := hkt p.1 ⟨hp.1.1.le, hp.1.2⟩
      refine ⟨Ioo s (k p.1) ×ˢ (univ : Set M), isOpen_Ioo.prod isOpen_univ,
        ⟨⟨hp.1.1, hk _ hp.1.2⟩, mem_univ _⟩, ?_⟩
      apply ContMDiffOn.congr ((hu _ hc).1.mono inter_subset_right)
      intro v hv
      exact congrArg (fun g : C^∞⟮I, M; ℝ⟯ => g v.2) (hzEq _ hc hv.2.1)
    · intro t ht x
      have hc := hkt t ⟨ht.1.le, ht.2⟩
      have ht' : t ∈ Ioo s (k t) := ⟨ht.1, hk _ ht.2⟩
      rw [hzEq _ hc ht']
      apply ((hu _ hc).2 t ht' x).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
      exact congrArg (fun g : C^∞⟮I, M; ℝ⟯ => g x) (hzEq _ hc hr)
  exact ⟨U, hU, hU0, hUB, fun V hv hv0 => heat_identify S hS hg hU hv (hU0.trans hv0.symm)⟩

end DifferentialGeometry.PDE.RicciFlow
end
