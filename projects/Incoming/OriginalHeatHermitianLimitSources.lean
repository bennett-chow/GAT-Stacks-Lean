/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianLimit
import OriginalHeatHermitianTestSources

/-! # Heat on the actual open sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A common ambient bounded datum on every regular sublevel. -/
def nativeHeatHermitianLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (ρ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℕ → ℝ) (f : M → ℝ) (K V B : ℝ),
    0 ≤ K → 0 ≤ V → 0 ≤ B → Measurable f → (∀ x, |f x| ≤ B) →
    let W := fun j => nativeStrictSublevel (ρ j) (l j)
    let O := fun j => (W j : Set M)
    let Ω := fun j => domain (ρ j) (l j)
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let ν := volume.restrict (Ioo 0 T)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
      tensorSq (g t) (ricciBilinear (g t)) x
    let J := fun t => ∫ x, C t x ∂m t
    (∀ j, IsCompact (Ω j) ∧ RegularLevel (E := E) (ρ j) (l j) ∧ Ω j ⊆ O (j + 1)) →
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ (∀ j, LeviNonnegative (g t) (ρ j) (l j)) ∧
      IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V ∧ Integrable (C t) (m t) ∧
      (∀ᵐ x ∂m t, -K ≤ metricScalarAt (g t) x) ∧ (∀ᵐ x ∂m t, ∀ᶠ j in atTop, x ∈ Ω j)) →
    Integrable J ν →
    ∃ U : ℕ → ℝ → M → ℝ,
      (∀ j, nativeKilledMember S c hT (ρ j) (l j) f B (U j)) ∧
      ∀ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (∀ᵐ t ∂ν, nativeScalarTestLimit (g t) O (fun j => U j t) (v t)) →
        ∀ a b : ℝ, 0 < a → a < b → b < T →
          nativeActionBound (volume.restrict (Icc a b)) m
            (fun t => tensorSq (g t) (hermitianHessian (g t) (v t)))
            (((1 + K * T) * (V * B ^ 2) / 2 / a + B ^ 2 * ∫ t, J t ∂ν) / 2)

/-- Choose paths for the restrictions of the same bounded datum before the
limiting field or the compact time interval is supplied. -/
theorem native_heat_hermitian_limit {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeHeatHermitianLimitContract S := by
  intro hS c T hT hreg ρ l f K V B hk hv hb hf hbound W O Ω g m ν C J hρ hG hJ
  let R := fun a : ℝ => ((1 + K * T) * (V * B ^ 2) / 2 / a + B ^ 2 * ∫ t, J t ∂ν) / 2
  have select (j : ℕ) : ∃ U, nativeKilledMember S c hT (ρ j) (l j) f B U ∧
      ∀ a b : ℝ, 0 < a → a < b → b < T →
        nativeActionBound (volume.restrict (Icc a b)) (fun t => (m t).restrict (Ω j))
          (fun t => tensorSq (g t) (hermitianHessian (g t) (U t))) (R a) := by
    let : SigmaCompactSpace (W j) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) (W j).isOpen)
    let SW := solutionOnRestrictOpen S (W j)
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) (W j) (SW.family.metric c)
    obtain ⟨_, _, _, hmap, F, _, _, _, _, _, _, _, h⟩ :=
      native_heat_hermitian_test S hS c T hT hreg (ρ j) (l j) (hρ j).1 (hρ j).2.1
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric c)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    have he : (Measure.map (Subtype.val : W j → M) μ) univ = μ univ :=
      Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ
    let : IsFiniteMeasure μ := ⟨by
      rw [← he, show Measure.map (Subtype.val : W j → M) μ =
        (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric c)).restrict (Ω j) from hmap c,
        Measure.restrict_apply_univ]
      exact (hρ j).1.measure_lt_top⟩
    have hi : MemLp (fun x : W j => f x) 2 μ := MemLp.of_bound
      (hf.comp continuous_subtype_val.measurable).aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound x)
    let p := hi.toLp _
    have hp : (p : W j → ℝ) =ᵐ[μ] fun x => f x := hi.coeFn_toLp
    have hB : ∀ᵐ x ∂μ, |p x| ≤ B := hp.mono fun x hx => by rw [hx]; exact hbound x
    obtain ⟨Y, u, w, hu, hbal, hrep, _, hj, _, _, _, _, ha, _, hd, hz, _, _, hmax⟩ := h p
    let U := fun t => nativeSublevelLift (W j) (w t)
    refine ⟨U, ⟨F, Y, u, w, hu, hbal, hrep, ?_, fun _ => rfl, hj, ?_, hd⟩, ?_⟩
    · rw [hz]
      exact hp
    · intro t ht x
      by_cases hx : x ∈ O j
      · rw [show U t x = w t ⟨x, hx⟩ from ((hj t ht).1 ⟨x, hx⟩).1]
        exact (hmax B hb hB ⟨t, ht.1.le, ht.2.le⟩).2.2 ht _
      · rw [show U t x = 0 from (hj t ht).2.1 x hx, abs_zero]
        exact hb
    apply ha K V B hk hv hb hB _ hJ
    filter_upwards [hG] with t ht
    obtain ⟨hg, hl, hfin, hvol, hC, hsc, _⟩ := ht
    exact ⟨hg, hl j, hfin, hvol, hC, ae_restrict_of_ae hsc⟩
  choose U hmem hact using select
  refine ⟨U, hmem, fun v hlim a b ha hab hbt => ?_⟩
  have hm : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (show Icc a b ⊆ Ioo 0 T from
      fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hbt⟩) le_rfl
  refine native_hermitian_limit g _ O Ω U v (R a) ?_ ?_ (fun j => hact j a b ha hab hbt)
  · exact fun j => ⟨(W j).isOpen, (hρ j).1, fun x hx => le_of_lt
      (show ρ j x < l j from hx), (hρ j).2.2⟩
  filter_upwards [ae_mono hm hG, ae_mono hm hlim,
    ae_mono hm (ae_restrict_mem measurableSet_Ioo)] with t ht ht' h
  refine ⟨ht.1, ht.2.2.2.2.2.2, fun j x hx => ?_, ht'⟩
  obtain ⟨_, _, _, w, _, _, _, _, hlift, hj, _⟩ := hmem j
  rw [hlift t]
  exact ((hj t h).1 ⟨x, hx⟩).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_hermitian_limit))


end DifferentialGeometry.PDE.RicciFlow
end
