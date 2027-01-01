/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointLimitSet
import RicciFlow.Bamler.Structure.ScaleNormalizedStrongStratum
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
/-! # Strong quantitative strata defined by original full-source limits
Bamler III v2, Proposition4903–4930(a): all convergent full point families,
frequently good indices and signed ranks. Staticity retains the documented
scale normalization. Quantitative covers require separate analytic suppliers.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal
universe u v
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
namespace Bamler.SmoothFlow
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {D : ℕ → RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := M i) (D i))
  (hi : ∀ i, OrdConnected (D i).carrier)
  (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
  (K : ∀ i, KernelFunction (M i))
  (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
  {Iinf A : Set ℝ} (Finf : MetricFlow.{u} Iinf)
variable (C : MetricFlow.Correspondence.{u, v}
  (I := fun o : Option ℕ => o.elim Iinf (fun i => (D i).carrier))
  ((fun o => match o with
    | none => Finf | some i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)) :
      ∀ o : Option ℕ, MetricFlow.{u} (o.elim Iinf (fun i => (D i).carrier))) A)

/-- Normalized strong strata defined using all original full-source point limits. -/
def strongQuantitativeLimitStratum (ε σ : ℝ) (k : ℕ) : Set Finf.SpaceTime :=
  C.eventualPointLimit (fun i => {z | (z.point, (z.time : ℝ)) ∈
    scaleNormalizedStrongQuantitativeStratum (S i) (K i) ε k σ (ENNReal.ofReal ε)}) ∅

theorem strongQuantitativeLimitStratum_mono_dimension (ε σ : ℝ)
    {k l : ℕ} (hkl : k ≤ l) :
    strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ⊆
      strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ l := by
  apply C.eventualPointLimit_mono
  intro i z hz
  exact scaleNormalizedStrongQuantitativeStratum_mono_dimension
    (S i) (K i) ε σ (ENNReal.ofReal ε) hkl hz

theorem not_mem_strongQuantitativeLimitStratum_iff
    {ε σ : ℝ} (hσ : 0 < σ) (hσε : σ < ε) (k : ℕ) (z : Finf.SpaceTime) :
    z ∉ strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ↔
      ∃ (x : ∀ i, M i) (t : ∀ i, (D i).carrier) (r : ℕ → ℝ),
        C.PointConvergesWithin
          (fun o => match o with | none => z.time | some i => t i)
          (fun o => match o with | none => z.point | some i => x i) ∅ ∧
        (∀ i, r i ∈ Ioo σ ε) ∧ ∃ᶠ i in atTop,
          (IsAlmostSelfsimilar (S i) (K i) (t i) ε (r i) (x i) ∧
            IsStronglySplit (S i).base.metric (K i) (t i) ε (r i) (x i) ((k : ℤ) + 1)) ∨
          (IsAlmostSelfsimilar (S i) (K i) (t i) ε (r i) (x i) ∧
            IsScaleNormalizedAlmostStatic (S i) (K i) (t i) ε (r i) (x i) ∧
            IsStronglySplit (S i).base.metric (K i) (t i) ε (r i) (x i) ((k : ℤ) - 1)) := by
  classical
  let Good (i : ℕ) (x : M i) (t r : ℝ) : Prop :=
    (IsAlmostSelfsimilar (S i) (K i) t ε r x ∧
      IsStronglySplit (S i).base.metric (K i) t ε r x ((k : ℤ) + 1)) ∨
    (IsAlmostSelfsimilar (S i) (K i) t ε r x ∧
      IsScaleNormalizedAlmostStatic (S i) (K i) t ε r x ∧
      IsStronglySplit (S i).base.metric (K i) t ε r x ((k : ℤ) - 1))
  have hε : 0 < ε := hσ.trans hσε
  have hnot (i : ℕ) (x : M i) (t : (D i).carrier) :
      (x, (t : ℝ)) ∉ scaleNormalizedStrongQuantitativeStratum (S i) (K i)
        ε k σ (ENNReal.ofReal ε) ↔ ∃ r, r ∈ Ioo σ ε ∧ Good i x t r := by
    constructor
    · intro hn
      by_contra hh
      apply hn
      refine ⟨t.2, fun r hr₁ hr₂ => ⟨?_, ?_⟩⟩
      · intro hg
        exact hh ⟨r, ⟨hr₁, (ENNReal.ofReal_lt_ofReal_iff hε).mp hr₂⟩, Or.inl hg⟩
      · intro hg
        exact hh ⟨r, ⟨hr₁, (ENNReal.ofReal_lt_ofReal_iff hε).mp hr₂⟩, Or.inr hg⟩
    · rintro ⟨r, hr, hg⟩ hz
      exact hg.elim (hz.2 r hr.1 ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hr.2)).1
        (hz.2 r hr.1 ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hr.2)).2
  have hiff := C.not_mem_eventualPointLimit_iff (J := ∅)
    (fun i => {z | (z.point, (z.time : ℝ)) ∈
      scaleNormalizedStrongQuantitativeStratum (S i) (K i) ε k σ (ENNReal.ofReal ε)}) z
  refine hiff.trans ?_
  constructor
  · rintro ⟨y, hy0, hy, hfreq⟩
    have hg : ∃ᶠ i in atTop, ∃ r, r ∈ Ioo σ ε ∧
        Good i (y (some i)).point (y (some i)).time r :=
      hfreq.mono fun i hi => (hnot i _ _).mp hi
    let r : ℕ → ℝ := fun i => if h : ∃ r, r ∈ Ioo σ ε ∧
        Good i (y (some i)).point (y (some i)).time r then h.choose else (σ + ε) / 2
    refine ⟨fun i => (y (some i)).point, fun i => (y (some i)).time, r, ?_, ?_, ?_⟩
    · subst z
      convert hy using 1
      · funext o
        cases o <;> rfl
      · apply Function.hfunext
        · rfl
        · intro o o' hoo
          cases hoo
          cases o <;> rfl
    · intro i
      dsimp only [r]
      split_ifs with hh
      · exact hh.choose_spec.1
      · constructor <;> linarith only [hσε]
    · apply hg.mono
      intro i hh
      change Good i _ _ (r i)
      simpa only [r, dite_eq_left hh] using hh.choose_spec.2
  · rintro ⟨x, t, r, hconv, hr, hfreq⟩
    refine ⟨(fun o => match o with | none => z | some i => ⟨t i, x i⟩),
      rfl, hconv, ?_⟩
    exact hfreq.mono fun i hg => (hnot i (x i) (t i)).mpr ⟨r i, hr i, hg⟩
end Bamler.SmoothFlow
