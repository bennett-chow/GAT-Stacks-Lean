/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugatePrefix
import OriginalConjugateProductSources

/-! # Conjugate heat on a relatively compact open set -/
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

/-- Fix the evolution before the forward source time and retain its signed energy
and actual gradient under any available scalar lower bound. -/
def nativeDomainConjugateContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c : ℝ) (ha : a < c), Icc a c ⊆ D.regular →
    ∀ W : TopologicalSpace.Opens M, IsCompact (closure (W : Set M)) →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let μ := fun t => riemannianVolumeMeasure I W (SW.family.metric t)
    let L := Lp ℝ 2 (μ c)
    let hT := sub_pos.mpr ha
    ∃ F : NativeSlabEvolution (c := c) SW hT,
      (∀ B : ℝ, 0 ≤ B →
        (∀ t ∈ Icc a c, ∀ x, -B ≤ metricScalarAt (SW.family.metric t) x) →
        ∀ h : L, F.scalarL2 h ⟨0, le_rfl, hT.le⟩ = h ∧
          nativeMovingSquare (SW.family.metric c) (fun t => SW.family.metric (c - t)) hT
            (fun r hr => F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩)
            (F.scalarH1 h) (F.scalarL2 h) B) ∧
      ∀ (s : ℝ) (hs : s ∈ Ico a c) (f : W → ℝ) (B : ℝ),
        Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
        ∃ U, ∃ z : L, nativeContinuousHeat SW s c U ∧ U s = f ∧
          (∀ t ∈ Ico s c, ∀ x, |U t x| ≤ B) ∧ (∀ᵐ x ∂μ c, |z x| ≤ B) ∧
          Tendsto (fun t => ∫ x, (U t x - z x) ^ 2 ∂μ c) (𝓝[<] c) (𝓝 0) ∧
          ∀ h : L,
            let τ : Icc (0 : ℝ) (c - a) :=
              ⟨c - s, sub_nonneg.mpr hs.2.le, sub_le_sub_left hs.1 c⟩
            Integrable (fun x => z x * h x) (μ c) ∧
            Integrable (fun x => f x * F.scalarL2 h τ x) (μ s) ∧
            (∫ x, z x * h x ∂μ c) = ∫ x, f x * F.scalarL2 h τ x ∂μ s


/-- Pair the actual finite-domain evolution without any prior comparison row. -/
theorem native_domain_conjugate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeDomainConjugateContract S := by
  intro hS a c ha hreg W hW _σ SW νW L hl
  have hr₀ : Icc (c - (c - a)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  obtain ⟨R, _⟩ := native_dirichlet_classical_heat S hS c _ hl hr₀ W hW
  have hSW := isSolutionOn_restrictOpen S hS W
  refine ⟨R, ?_, ?_⟩
  · intro B hB hK
    exact native_reverse_square SW hSW c _ hl hr₀ R B hB (by rwa [sub_sub_cancel])
  intro s hs f B hf hB hb
  have h := hs.2
  have hr := (Icc_subset_Icc hs.1 le_rfl).trans hreg
  let μ := νW c
  have hT := sub_pos.mpr h
  have hr' : Icc (c - (c - s)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  obtain ⟨F, P, hP, _, _, _, hpath⟩ :=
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
  obtain ⟨Y, u, w, hp, he, hw, hd, h0, ht, _, hbound⟩ := hpath (hi.toLp f)
  have hz : (u ⟨0, le_rfl, hT.le⟩ : W → ℝ) =ᵐ[μ] f := by
    rw [h0]
    exact hi.coeFn_toLp
  have hf' : ∀ᵐ x ∂μ, |hi.toLp f x| ≤ B := hi.coeFn_toLp.mono fun x hx => hx.symm ▸ hb x
  have hcomp : nativeHeatComparisonPath SW c (c - s) B w := by
    refine ⟨hw.1, fun r h' => ⟨(hw.2 r h').1, fun x => ⟨?_, hd r h' x⟩⟩⟩
    exact (hbound B hB hf' ⟨r, h'.1.le, h'.2.le⟩).2.2 h' x
  obtain ⟨v, hv, hsq, hev⟩ := native_elapsed_heat_trace SW hSW s c h hr f B w u hf
    hcomp he.1 hz (fun r h' => (hw.2 r h').2.1)
  have hcap (t : ℝ) (ht : t ∈ Ioo s c) (x : W) : |v t x| ≤ B := by
    rw [hev t ht x]
    exact ((hcomp.2 _ ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 _⟩).2 x).1
  obtain ⟨U, hU, hu, hu'⟩ :=
    native_heat_square_continuity SW hSW s c h (Ico_subset_Icc_self.trans hr) f v hf hv hsq
      (fun b h' => ⟨B, fun t ht => hcap t ⟨ht.1, ht.2.trans_lt h'.2⟩⟩)
  have hz' := (hbound B hB hf' ⟨c - s, hT.le, le_rfl⟩).1
  rw [ht] at hz'
  refine ⟨U, P (hi.toLp f), hU, hu, ?_, hz', ?_⟩
  · intro r h' x
    rcases h'.1.eq_or_lt with h₁ | h₁
    · rw [← h₁, hu]
      exact hb x
    rw [hu' r ⟨h₁, h'.2⟩ x]
    exact hcap r ⟨h₁, h'.2⟩ x
  apply native_conjugate_prefix SW hSW c _ hl hr₀ R s h (sub_le_sub_left hs.1 c)
    F P hP (hi.toLp f) f u U hi.coeFn_toLp he.1 ht
  intro t ht'
  have hr' : t - s ∈ Ioo 0 (c - s) := ⟨sub_pos.mpr ht'.1, sub_lt_sub_right ht'.2 _⟩
  have heq : U t = w (t - s) := funext fun x => (hu' t ht' x).trans (hev t ht' x)
  rw [heq]
  exact (hw.2 _ hr').2.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_domain_conjugate))

end DifferentialGeometry.PDE.RicciFlow
end
