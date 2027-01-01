/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingComparison

/-! # From affine coordinates to the normalized projective rays -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- Normalize the degree-one coordinate rows of a fixed immersion.
Transfer them to the ordinary chart at each point, including the
injectivity of the derivative and an affine linear functional. -/
def nativeDiscMarkingEmbeddingContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {l : ℕ} (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F)
    (k : Y → Fin l) (W : Y → F → Fin l → ℂ),
    (∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) →
    (∀ y, y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y) →
    (∀ y, AnalyticOnNhd ℂ (W y) (U y) ∧ (∀ z ∈ U y, W y z (k y) = 1) ∧
      Function.Injective (fderiv ℂ (fun z (i : {i : Fin l // i ≠ k y}) => W y z i) (c y y))) →
    (∀ y x, x ∈ (c y).source → c y x ∈ U y →
      ∃ r : ℂ, W x (c x x) = r • W y (c y x)) →
    let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
    let V := fun x => (‖e (W x (c x x))‖ : ℂ)⁻¹ • e (W x (c x x))
    (∀ y, ‖V y‖ = 1) ∧
    ∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin l)
      ∃ (Z : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ Z (q y) ∧
        Function.Injective (fderiv ℂ Z (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (Z (q x)) = 1 ∧ ∃ r : ℂ, V x = r • Z (q x))

omit [T2Space M] [SigmaCompactSpace M] in
private lemma embedding_change (y : M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hy : y ∈ c.source) :
    let q := chartAt E y
    let ψ := c ∘ q.symm
    ψ (q y) = c y ∧ AnalyticAt ℂ ψ (q y) ∧ Function.Injective (fderiv ℂ ψ (q y)) := by
  intro q ψ
  have hq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) y
  have hx : y ∈ q.source := mem_chart_source E y
  have he : ψ (q y) = c y := congrArg c (q.left_inv hx)
  let U := q.target ∩ q.symm ⁻¹' c.source
  have hu : IsOpen U :=
    q.isOpen_inter_preimage_symm c.open_source
  have h₀ : q y ∈ U := ⟨q.map_source hx, by simpa only [mem_preimage, q.left_inv hx] using hy⟩
  have ha : AnalyticAt ℂ ψ (q y) := by
    refine native_disc_chart_analytic ψ U hu ?_ _ h₀
    intro z hz
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hq hz.1))
  have hd : DifferentiableAt ℂ (q ∘ c.symm) (ψ (q y)) := by
    rw [he]
    have hm : c.symm (c y) ∈ q.source := by rwa [c.left_inv hy]
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hq hm).comp (c y)
        (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)))).differentiableAt (by simp)
  have hi : (q ∘ c.symm) ∘ ψ =ᶠ[𝓝 (q y)] id := by
    filter_upwards [hu.mem_nhds h₀] with z hz
    exact (congrArg q (c.left_inv hz.2)).trans (q.right_inv hz.1)
  have hleft := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hd ha.differentiableAt, fderiv_id] at hleft
  have hi' : Function.LeftInverse (fderiv ℂ (q ∘ c.symm) (ψ (q y)))
      (fderiv ℂ ψ (q y)) := fun v => DFunLike.congr_fun hleft v
  exact ⟨he, ha, hi'.injective⟩

private lemma embedding_full {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : ℕ} (W : F → Fin l → ℂ) (p : F) (k : Fin l)
    (ha : AnalyticAt ℂ W p)
    (hi : Function.Injective (fderiv ℂ (fun z (i : {i : Fin l // i ≠ k}) => W z i) p)) :
    Function.Injective (fderiv ℂ W p) := by
  let D : (Fin l → ℂ) →L[ℂ] ({j : Fin l // j ≠ k} → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val
  change Function.Injective (fderiv ℂ (D ∘ W) p) at hi
  rw [fderiv_comp _ D.differentiableAt ha.differentiableAt, D.fderiv] at hi
  intro u v huv
  exact hi (congrArg D huv)

/-- The normalized coordinate row defines one ray on each overlap.
The original immersion remains injective after the two chart changes. -/
theorem native_disc_marking_embedding : nativeDiscMarkingEmbeddingContract := by
  intro F _ _ _ Y _ _ _ l c U k W hc hu hw hrel e V
  constructor
  · intro y
    have h0 : W y (c y y) ≠ 0 := by
      intro h
      have he := (hw y).2.1 _ (hu y).2.2.2
      rw [h, Pi.zero_apply] at he
      exact zero_ne_one he
    have hn : e (W y (c y y)) ≠ 0 := fun h => h0 (e.injective (h.trans (e.map_zero).symm))
    unfold V
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  intro y q A
  let ψ := c y ∘ q.symm
  obtain ⟨hy, ho, _, hy'⟩ := hu y
  obtain ⟨h₀, ha, hi⟩ := embedding_change y (c y) (hc y) hy
  change ψ (q y) = c y y at h₀
  have hu' : ψ (q y) ∈ U y := h₀.symm ▸ hy'
  have hw' := (hw y).1 (ψ (q y)) hu'
  let Z := e ∘ W y ∘ ψ
  let L : A →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin l => ℂ) (k y)).comp e.symm.toContinuousLinearMap
  refine ⟨Z, L, (e.toContinuousLinearMap.analyticAt _).comp (hw'.comp ha), ?_, ?_⟩
  · have hd := embedding_full (W y) _ (k y) ((hw y).1 _ hy') (hw y).2.2
    have hd' : Function.Injective (fderiv ℂ (W y) (ψ (q y))) := by rwa [h₀]
    change Function.Injective (fderiv ℂ (e.toContinuousLinearMap ∘ W y ∘ ψ) (q y))
    rw [fderiv_comp _ e.toContinuousLinearMap.differentiableAt (hw'.comp ha).differentiableAt,
      e.toContinuousLinearMap.fderiv, fderiv_comp _ hw'.differentiableAt ha.differentiableAt]
    exact e.injective.comp (hd'.comp hi)
  have hq : y ∈ q.source := mem_chart_source F y
  filter_upwards [q.open_source.mem_nhds hq, (c y).open_source.mem_nhds hy,
    (c y).continuousAt hy (ho.mem_nhds hy')] with x hx hyx hux
  have he : Z (q x) = e (W y (c y x)) := by
    simp only [Z, ψ, Function.comp_apply, q.left_inv hx]
  rw [he]
  constructor
  · change e.symm (e (W y (c y x))) (k y) = 1
    rw [e.symm_apply_apply]
    exact (hw y).2.1 _ hux
  obtain ⟨r, hr⟩ := hrel y x hyx hux
  refine ⟨(‖e (W x (c x x))‖ : ℂ)⁻¹ * r, ?_⟩
  unfold V
  rw [hr, map_smul, smul_smul]

end DifferentialGeometry.PDE.RicciFlow
end
