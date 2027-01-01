/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetComparison
import RicciFlow.Analysis.Manifold.ChartJetSub
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Recovering actual local jet continuity from finite observations

Continuity of actual observations in one covering finite family transfers
to every finite compact chart family. Evaluation then recovers joint
continuity of the actual spatial jets on open core interiors.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P]

/-- Continuity of actual Cm observations in a covering family transfers to
any finite compact-core family, without an extra spatial derivative. -/
theorem continuous_finiteChartJetObservation_of_cover
    {ι κ : Type*} [Finite ι] [Finite κ]
    (A : ι → CompactPreferredChartCore I M) (B : κ → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ j, y ∈ (extChartAt I (B j).center).symm '' (B j).carrier)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation B m (f p) (hf p))) :
    Continuous (fun p => finiteChartJetObservation A m (f p) (hf p)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨D, _, hD⟩ := exists_finiteChartJetObservation_norm_le A B hcover m
  let a (p : P) := finiteChartJetObservation A m (f p) (hf p)
  let b (p : P) := finiteChartJetObservation B m (f p) (hf p)
  have hb (p q : P) : ‖a p - a q‖ ≤ D * ‖b p - b q‖ := by
    have h := hD (f p - f q) ((hf p).sub (hf q))
    simp only [finiteChartJetObservation_sub A m (f p) (f q) (hf p) (hf q),
      finiteChartJetObservation_sub B m (f p) (f q) (hf p) (hf q)] at h
    exact h
  apply continuous_iff_continuousAt.mpr
  intro p
  have hbcont : Tendsto b (𝓝 p) (𝓝 (b p)) := hc.continuousAt
  have hbn := (tendsto_iff_norm_sub_tendsto_zero (f := b) (a := 𝓝 p) (b := b p)).mp hbcont
  have ht : Tendsto (fun q => D * ‖b q - b p‖) (𝓝 p) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := D)).mul hbn
    simpa only [mul_zero] using h
  have hn : Tendsto (fun q => ‖a q - a p‖) (𝓝 p) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun q => hb q p) ht
  have ha := (tendsto_iff_norm_sub_tendsto_zero (f := a) (a := 𝓝 p) (b := a p)).mpr hn
  exact ha

omit [T2Space M] in
/-- The actual jet fields on a compact core are jointly continuous when their
observation family is continuous. -/
theorem continuous_iteratedFDeriv_chart_core_of_observation
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p)))
    (i : ι) {q : ℕ} (hq : q ≤ m) :
    Continuous (fun z : P × (K i).carrier => iteratedFDeriv ℝ q
      (fun x => f z.1 ((extChartAt I (K i).center).symm x)) z.2.val) := by
  let j : Fin (m + 1) := ⟨q, by omega⟩
  have hh : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have he := continuous_eval.comp ((hh.comp continuous_fst).prodMk continuous_snd)
  exact he

omit [T2Space M] in
/-- On open core interiors these are actual derivatives on the original open
chart domain; they remain jointly continuous in the arbitrary parameter. -/
theorem continuousOn_iteratedFDeriv_chart_interior_of_observation
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p)))
    (i : ι) {q : ℕ} (hq : q ≤ m) :
    ContinuousOn (fun z : P × E => iteratedFDeriv ℝ q
      (fun x => f z.1 ((extChartAt I (K i).center).symm x)) z.2)
      (univ ×ˢ interior (K i).carrier) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun z : (univ : Set P) ×ˢ interior (K i).carrier =>
      (z.val.1, (⟨z.val.2, interior_subset z.property.2⟩ : (K i).carrier))) :=
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  exact (continuous_iteratedFDeriv_chart_core_of_observation K m f hf hc i hq).comp hmap

omit [T2Space M] in
/-- A covering actual observation family controls continuity at every manifold
point, using only its order-zero component. -/
theorem continuous_apply_of_finiteChartObservation
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p))) (x : M) :
    Continuous (fun p => f p x) := by
  obtain ⟨i, y, hy, rfl⟩ := hcover x
  have hj := continuous_iteratedFDeriv_chart_core_of_observation K m f hf hc i
    (q := 0) (Nat.zero_le m)
  have hh := hj.comp (continuous_id.prodMk
    (continuous_const : Continuous (fun _ : P => (⟨y, hy⟩ : (K i).carrier))))
  have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ
    (fun _ => 0)).continuous.comp hh
  simp only [Function.comp_def, id_eq, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply] at he
  exact he

end ChartedSpace
