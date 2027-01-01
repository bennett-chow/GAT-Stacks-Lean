/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointprime

/-! # Building crossing charts from transverse local equations -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

/-- Ordinary transversality of the reduced equations through each point.
Their metrics are smooth in the original trivializations. -/
def nativeDiscPointAxes (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] {δ : Type*}
    (r : Y → δ → ℝ) : Prop :=
  ∀ p : Y, ∃ (I : Finset δ) (g : δ → Y → ℂ) (H : δ → Y → ℝ),
    (∀ i ∉ I, 0 < r p i) ∧ (∀ i ∈ I, g i p = 0) ∧
    (∀ᶠ y in 𝓝 p, ∀ i, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (g i) y ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y ∧ r y i = H i y * ‖g i y‖ ^ 2) ∧
    LinearIndependent ℂ (fun i : I =>
      (fderiv ℂ (g i ∘ (chartAt F p).symm) (chartAt F p p)).toLinearMap)

/-- Simultaneously straighten the active equations, preserving their smooth weights. -/
def nativeDiscMarkingPointaxesContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    {δ : Type*} (r : Y → δ → ℝ) (n : ℕ), Module.finrank ℂ E = n + 2 →
    nativeDiscPointAxes E r →
    (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y l)) ∧
    (∀ p, ∃ b : OpenPartialHomeomorph Y (Model (n + 2)),
      p ∈ b.source ∧ b p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ b b.source ∧
      ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ b.symm b.target ∧
      ∃ (J₀ : Finset δ) (k : δ → Fin (n + 2)),
        Set.InjOn k (J₀ : Set δ) ∧ nativeDiscAxisGerms r p b J₀ k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private lemma complete_rows {ι : Type*} {n : ℕ} (hn : Module.finrank ℂ E = n)
    (f : ι → E →L[ℂ] ℂ) (h : LinearIndependent ℂ fun i => (f i).toLinearMap) :
    ∃ (D : E ≃L[ℂ] (Fin n → ℂ)) (j : ι → Fin n), Function.Injective j ∧
      ∀ i, (ContinuousLinearMap.proj (j i)).comp D.toContinuousLinearMap = f i := by
  classical
  let v : ι → Module.Dual ℂ E := fun i => (f i).toLinearMap
  let U := h.linearIndepOn_id.extend (Set.subset_univ (Set.range v))
  let B : Module.Basis U ℂ (Module.Dual ℂ E) := Module.Basis.extend h.linearIndepOn_id
  have hf : Module.finrank ℂ (Module.Dual ℂ E) = n := by simpa using hn
  let ρ := B.indexEquiv (Module.finBasisOfFinrankEq ℂ (Module.Dual ℂ E) hf)
  let b := B.reindex ρ
  let k : ι → U := fun i => ⟨v i, Module.Basis.subset_extend h.linearIndepOn_id
    (Set.mem_range_self i)⟩
  let T : E ≃ₗ[ℂ] (Fin n → ℂ) := (Module.evalEquiv ℂ E).trans (b.constr ℂ).symm
  refine ⟨T.toContinuousLinearEquiv, ρ ∘ k, ?_, ?_⟩
  · exact ρ.injective.comp fun i l he => h.injective (congrArg Subtype.val he)
  · intro i
    ext x
    change b (ρ (k i)) x = f i x
    rw [show b (ρ (k i)) = B (k i) by simp [b]]
    rw [show B (k i) = v i from Module.Basis.extend_apply_self _ _]
    rfl

private lemma nonlinear_rows {ι : Type*} {n : ℕ} (hn : Module.finrank ℂ E = n + 2)
    (g : ι → E → ℂ) (x : E) (h₀ : ∀ i, g i x = 0)
    (hg : ∀ i, ∀ᶠ z in 𝓝 x, ContDiffAt ℂ ∞ (g i) z)
    (hi : LinearIndependent ℂ fun i => (fderiv ℂ (g i) x).toLinearMap) :
    ∃ (G : E → Model (n + 2)) (D : E ≃L[ℂ] Model (n + 2)) (j : ι → Fin (n + 2)),
      Function.Injective j ∧ (∀ i z, coord n (j i) (G z) = g i z) ∧ G x = 0 ∧
      HasFDerivAt G D.toContinuousLinearMap x ∧ ∀ᶠ z in 𝓝 x, ContDiffAt ℂ ∞ G z := by
  obtain ⟨D, j, hj, hD⟩ := complete_rows hn (fun i => fderiv ℂ (g i) x) hi
  let d (k : Fin (n + 2)) := (ContinuousLinearMap.proj k).comp D.toContinuousLinearMap
  have aux (k : Fin (n + 2)) : ∃ f : E → ℂ, f x = 0 ∧ HasFDerivAt f (d k) x ∧
      (∀ᶠ z in 𝓝 x, ContDiffAt ℂ ∞ f z) ∧ ∀ i, j i = k → g i = f := by
    by_cases hk : k ∈ Set.range j
    · obtain ⟨i, rfl⟩ := hk
      refine ⟨g i, h₀ i, ?_, hg i, fun l hl => congrArg g (hj hl)⟩
      unfold d
      rw [hD]
      exact ((hg i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    · exact ⟨fun z => d k z - d k x, sub_self _,
        (d k).hasFDerivAt.sub_const _, Eventually.of_forall fun z =>
          (d k).contDiff.contDiffAt.sub contDiffAt_const,
        fun i h => (hk ⟨i, h⟩).elim⟩
  choose f hf hder hsm heq using aux
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 2) => ℂ)).symm
  let W := fun z k => f k z
  have hw : HasFDerivAt W D.toContinuousLinearMap x := hasFDerivAt_pi'.mpr hder
  refine ⟨L ∘ W, D.trans L, j, hj, ?_, ?_, L.hasFDerivAt.comp x hw, ?_⟩
  · intro i z
    rw [heq _ i rfl]
    rfl
  · exact (congrArg L (show W x = 0 from funext hf)).trans (map_zero L)
  · filter_upwards [eventually_all.mpr hsm] with z hz
    exact L.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr hz)

private lemma smooth_local_inverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G : E → F) (D : E ≃L[ℂ] F) (x : E) (hD : HasFDerivAt G D.toContinuousLinearMap x)
    (hg : ∀ᶠ z in 𝓝 x, ContDiffAt ℂ ∞ G z) :
    ∃ e : OpenPartialHomeomorph E F, (⇑e) = G ∧ x ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℂ ∞ e z) ∧ ∀ z ∈ e.target, ContDiffAt ℂ ∞ e.symm z := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hx := hg.self_of_nhds
  have hi : (fderiv ℂ G x).IsInvertible := ⟨D, hD.fderiv.symm⟩
  have he := (hx.continuousAt_fderiv hn).eventually hi.eventually_nhds
  obtain ⟨U, hU, hu, hp⟩ := mem_nhds_iff.mp (hg.and he)
  let e := hx.toOpenPartialHomeomorph G hD hn
  let b := e.restr U
  have hb (z) (hz : z ∈ b.source) : ContDiffAt ℂ ∞ G z ∧ (fderiv ℂ G z).IsInvertible := by
    rw [show b.source = _ from e.restr_source' U hu] at hz
    exact hU hz.2
  refine ⟨b, rfl, ?_, fun z hz => (hb z hz).1, ?_⟩
  · rw [show b.source = _ from e.restr_source' U hu]
    exact ⟨hx.mem_toOpenPartialHomeomorph_source hD hn, hp⟩
  · intro z hz
    obtain ⟨h, L, hl⟩ := hb _ (b.map_target hz)
    have hf := (h.differentiableAt hn).hasFDerivAt
    rw [← hl] at hf
    exact b.contDiffAt_symm hz hf h

/-- The selected coordinates agree with the given reduced equations themselves.
The remaining rows are affine coordinates from a completion in the complex dual. -/
theorem native_disc_marking_pointaxes : nativeDiscMarkingPointaxesContract := by
  classical
  intro E _ _ _ Y _ _ _ δ r n hn h
  constructor
  · intro i p
    obtain ⟨_, g, H, _, _, hw, _⟩ := h p
    obtain ⟨hg, hh, _⟩ := hw.self_of_nhds i
    have h' : ContDiffAt ℂ ∞ (g i ∘ (chartAt E p).symm) (chartAt E p p) := by
      rw [contMDiffAt_iff_source] at hg
      simpa [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] using hg
    have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => ‖g i y‖ ^ 2) p :=
      contMDiffAt_iff_source.mpr ((h'.restrict_scalars ℝ).norm_sq ℂ).contMDiffAt.contMDiffWithinAt
    exact (hh.mul hu).congr_of_eventuallyEq (hw.mono fun _ hy => (hy i).2.2.2)
  intro p
  obtain ⟨I, g, H, h₁, h₀, hw, hd⟩ := h p
  let c := chartAt E p
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) p
  have hp : p ∈ c.source := mem_chart_source E p
  have ht := c.map_source hp
  have hlim : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa only [c.left_inv hp] using (c.continuousAt_symm ht).tendsto
  let f (i : I) := g i ∘ c.symm
  have hg (i : I) : ∀ᶠ z in 𝓝 (c p), ContDiffAt ℂ ∞ (f i) z := by
    filter_upwards [c.open_target.eventually_mem ht, hlim.eventually hw] with z hz h
    exact ((h i).1.comp z (contMDiffAt_symm_of_mem_maximalAtlas hc hz)).contDiffAt
  have hz (i : I) : f i (c p) = 0 := by
    rw [show f i (c p) = _ from Function.comp_apply .., c.left_inv hp]
    exact h₀ i i.property
  obtain ⟨G, D, j, hj, hG, hzero, hD, hs⟩ := nonlinear_rows hn f (c p) hz hg hd
  obtain ⟨e, he, hmem, he₁, he₂⟩ := smooth_local_inverse G D (c p) hD hs
  let b := c.trans e
  have hb : p ∈ b.source := ⟨hp, hmem⟩
  have hb₀ : b p = 0 := by change e (c p) = 0; rwa [he]
  have hb' : 0 ∈ b.target := hb₀ ▸ b.map_source hb
  have hbp : b.symm 0 = p := by rw [← hb₀, b.left_inv hb]
  have hb₂ (z) (hz : z ∈ b.target) :
      ContMDiffAt 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, E) ∞ b.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hz.2).comp z
      ((he₂ z hz.1).restrict_scalars ℝ).contMDiffAt
  let k (i : δ) := if hi : i ∈ I then j ⟨i, hi⟩ else 0
  have hk (i : δ) (hi : i ∈ I) : k i = j ⟨i, hi⟩ := by simp [k, hi]
  refine ⟨b, hb, hb₀, ?_, ?_, I, k, ?_, h₁, ?_⟩
  · intro y hy
    exact ((he₁ _ hy.2).contMDiffAt.comp y
      (contMDiffAt_of_mem_maximalAtlas hc hy.1)).contMDiffWithinAt
  · intro z hz
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc hz.2).comp z
      (he₂ z hz.1).contMDiffAt).contMDiffWithinAt
  · intro i hi l hl hkl
    rw [hk i hi, hk l hl] at hkl
    exact congrArg Subtype.val (hj hkl)
  · intro i hi
    refine ⟨H i ∘ b.symm, ?_, ?_⟩
    · rw [Function.comp_apply, hbp]
      exact (hw.self_of_nhds i).2.2.1
    have hbt : Tendsto b.symm (𝓝 0) (𝓝 p) := by
      simpa only [hbp] using (b.continuousAt_symm hb').tendsto
    filter_upwards [b.open_target.eventually_mem hb', hbt.eventually hw] with z hz h
    refine ⟨((h i).2.1.comp z (hb₂ z hz)).contDiffAt, ?_⟩
    have hc' : coord n (k i) z = g i (b.symm z) := by
      have h := hG ⟨i, hi⟩ (e.symm z)
      rw [← he, e.right_inv hz.1] at h
      rw [hk i hi]
      exact h
    rw [hc']
    exact (h i).2.2.2

end DifferentialGeometry.PDE.RicciFlow
end
