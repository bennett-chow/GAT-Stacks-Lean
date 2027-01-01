/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter

/-!
# Continuous parameter families of actual finite chart observations

The parameter need only be topological when the actual spatial jets are
jointly continuous. Joint finite differentiability is a sufficient condition
for a normed parameter. No extra spatial derivative is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P]

/-- Observe the actual finite-smooth slices on the parameter set, with zero
outside that set solely to make the map total. -/
def finiteChartJetFamily {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p)) (p : P) : FiniteChartJetSpace K m := by
  classical
  exact if hp : p ∈ T then finiteChartJetObservation K m (f p) (hf p hp) else 0

omit [TopologicalSpace P] in
/-- Inside the parameter set this is exactly the actual slice observation. -/
theorem finiteChartJetFamily_eq {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p)) {p : P} (hp : p ∈ T)
    (hfp : ContMDiff I 𝓘(ℝ, ℝ) m (f p)) :
    finiteChartJetFamily K m T f hf p = finiteChartJetObservation K m (f p) hfp := by
  simp only [finiteChartJetFamily, dite_eq_left hp]

/-- Continuous actual spatial jets on compact cores give continuity in the
existing finite observation space, for an arbitrary topological parameter. -/
theorem continuousOn_finiteChartJetFamily {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hj : ∀ i, ∀ q ≤ m, ContinuousOn
      (fun z : P × (K i).carrier => iteratedFDeriv ℝ q
        (fun x => f z.1 ((extChartAt I (K i).center).symm x)) z.2.val) (T ×ˢ univ)) :
    ContinuousOn (finiteChartJetFamily K m T f hf) T := by
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro q
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  apply (hj i q.val (by omega)).congr
  intro p hp
  change (finiteChartJetFamily K m T f hf p.1 i q) p.2 = _
  simp only [finiteChartJetFamily, dite_eq_left hp.1, finiteChartJetObservation]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A slice of a jointly finite-smooth parameter family has the same finite regularity. -/
theorem contMDiff_parameter_slice {T : Set V} {f : V → M → ℝ} {m : ℕ}
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    {p : V} (hp : p ∈ T) : ContMDiff I 𝓘(ℝ, ℝ) m (f p) := by
  rw [← contMDiffOn_univ]
  exact hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ _ => ⟨hp, mem_univ _⟩)

omit [I.Boundaryless] in
private theorem parameter_chart_contDiffOn {T : Set V} {f : V → M → ℝ} {m : ℕ}
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ))
    (a : M) : ContDiffOn ℝ m (fun p : V × E => f p.1 ((extChartAt I a).symm p.2))
      (T ×ˢ (extChartAt I a).target) := by
  have h := hf.comp (contMDiffOn_fst.prodMk
    ((contMDiffOn_extChartAt_symm (I := I) (n := m) a).comp contMDiffOn_snd
      (show MapsTo Prod.snd (T ×ˢ (extChartAt I a).target)
        (extChartAt I a).target from fun _ hp => hp.2)))
    (show MapsTo (fun p : V × E => (p.1, (extChartAt I a).symm p.2))
      (T ×ˢ (extChartAt I a).target) (T ×ˢ univ) from fun _ hp => ⟨hp.1, mem_univ _⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn

/-- Joint Cm regularity suffices for continuity of the actual order-m observations;
no derivative above m is used and the parameter set need not be open. -/
theorem continuousOn_finiteChartJetFamily_of_contMDiff {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) (T : Set V) (f : V → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hjoint : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) m (Function.uncurry f) (T ×ˢ univ)) :
    ContinuousOn (finiteChartJetFamily K m T f hf) T := by
  apply continuousOn_finiteChartJetFamily K m T f hf
  intro i q hq
  have hc := ((parameter_chart_contDiffOn hjoint (K i).center).iteratedFDeriv_snd
    (G := fun p x => f p ((extChartAt I (K i).center).symm x))
    (isOpen_extChartAt_target (K i).center) q (m := 0)
    (by exact_mod_cast (show 0 + q ≤ m by omega))).continuousOn
  exact hc.comp (continuousOn_fst.prodMk
    (continuous_subtype_val.comp_continuousOn continuousOn_snd))
    (show MapsTo (fun p : V × (K i).carrier => (p.1, p.2.val))
      (T ×ˢ univ) (T ×ˢ (extChartAt I (K i).center).target) from
      fun _ hp => ⟨hp.1, (K i).subset_target (Subtype.property _)⟩)

end ChartedSpace
