/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.PositiveReal11Metric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

/-! # Actual divisor chart tensors -/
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
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The diagonal twist of the actual pullback, including over
the coordinate hyperplanes. -/
def nativeDiscChartField {n : ℕ} (Θ : Form E M 2) (ψ : Model (n + 1) → M) :
    Semipositive.Field n := fun x =>
  let e : Model (n + 1) →L[ℝ] TangentSpace II (ψ x) := mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x
  (Θ.twistedBilinear J (ψ x)).bilinearComp e e

/-- Construct the local metric and the smooth semipositive
field on the whole ball from the ambient forms and immersion. -/
def nativeDiscChartTensorsContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ Θ : Form E M 2, IsSemipositive11 Θ →
  ∀ (n : ℕ) (U : TopologicalSpace.Opens (Model (n + 1))) (ψ : Model (n + 1) → M),
    ContMDiffOn 𝓘(ℝ, Model (n + 1)) II ∞ ψ U →
    (∀ x ∈ (U : Set (Model (n + 1))),
      MDifferentiableAt 𝓘(ℂ, Model (n + 1)) 𝓘(ℂ, E) ψ x ∧
        Function.Injective (mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x)) →
    SemipositiveGeometry U (nativeDiscChartField Θ ψ) ∧
    ∃ g : LocalMetric n U, Kahler.Hermitian g ∧ ∀ x ∈ (U : Set (Model (n + 1))),
      let e := mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x
      ∀ v w, g.inner x v w = h.inner (ψ x) (e v) (e w)

open private twoFormCurry twoFormCurry_apply from RicciFlow.Analysis.Complex.PositiveReal11Metric
open private patch_J from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAdaptedPatch
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

private def flat_pull {d : ℕ} (Θ : Form E M 2) (ψ : Model d → M)
    (x : Model d) : RealForm d 2 :=
  (Θ (ψ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Model d) II ψ x)

omit [FiniteDimensional ℂ E] in
private lemma flat_smooth {d : ℕ} (U : TopologicalSpace.Opens (Model d)) (Θ : Form E M 2)
    (ψ : Model d → M) (hs : ContMDiffOn 𝓘(ℝ, Model d) II ∞ ψ U) :
    ContDiffOn ℝ ∞ (flat_pull Θ ψ) U := by
  intro z hz
  let α : ∀ y : M, TangentSpace II y [⋀^Fin 2]→L[ℝ] ℝ := fun y => Θ y
  have hf := hs.contMDiffAt (U.isOpen.mem_nhds hz)
  have hα : ContMDiffAt II ((II).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace II) ℝ
          (Bundle.Trivial M ℝ)))) (ψ z) := Θ.contMDiff (ψ z)
  have h := hf.alternating_pullback hα
  rw [contMDiffAt_section] at h
  have h₂ : ContDiffAt ℝ ∞ (flat_pull Θ ψ) z := by
    refine contMDiffAt_iff_contDiffAt.mp
      (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact (trivializationAt_continuousAlternatingMap_modelSpace 2 z y _).symm
  exact h₂.contDiffWithinAt

omit [FiniteDimensional ℂ E] in
private lemma chart_field_apply {n : ℕ} (Θ : Form E M 2) (ψ : Model (n + 1) → M)
    (x : Model (n + 1)) (v w : Model (n + 1)) :
    let e := mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x
    nativeDiscChartField Θ ψ x v w = Θ (ψ x) ![e v, J (ψ x) (e w)] := by
  intro e
  exact Θ.twistedBilinear_apply J (ψ x) (e v) (e w)

omit [FiniteDimensional ℂ E] in
private lemma field_smooth {n : ℕ} (U : TopologicalSpace.Opens (Model (n + 1)))
    (Θ : Form E M 2) (ψ : Model (n + 1) → M) (hs : ContMDiffOn 𝓘(ℝ, Model (n + 1)) II ∞ ψ U)
    (hd : ∀ x ∈ (U : Set (Model (n + 1))), MDifferentiableAt 𝓘(ℂ, Model (n + 1)) 𝓘(ℂ, E) ψ x) :
    ContDiffOn ℝ ∞ (nativeDiscChartField Θ ψ) U := by
  let c := twoFormCurry (E := Model (n + 1))
  let j := complexJ (n + 1)
  let flip := (ContinuousLinearMap.flipₗᵢ ℝ (Model (n + 1)) (Model (n + 1))
    ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := flip.contDiff.comp_contDiffOn (c.contDiff.comp_contDiffOn (flat_smooth U Θ ψ hs))
  have h₂ : ContDiffOn ℝ ∞ (fun x => (c (flat_pull Θ ψ x)).flip.comp j) U :=
    h₁.clm_comp contDiffOn_const
  apply (flip.contDiff.comp_contDiffOn h₂).congr
  intro x hx
  ext v w
  change nativeDiscChartField Θ ψ x v w = c (flat_pull Θ ψ x) v (j w)
  erw [chart_field_apply, twoFormCurry_apply, flat_pull, compContinuousLinearMap_apply]
  let e := mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x
  have he : e ∘ ![v, j w] = ![e v, J (ψ x) (e w)] := by
    funext i
    fin_cases i
    · rfl
    exact patch_J ψ x (hd x hx) w
  exact congrArg (fun b => Θ (ψ x) b) he.symm

omit [FiniteDimensional ℂ E] in
private lemma field_properties {n : ℕ} (Θ : Form E M 2) (hΘ : IsSemipositive11 Θ)
    (ψ : Model (n + 1) → M) (x : Model (n + 1))
    (hd : MDifferentiableAt 𝓘(ℂ, Model (n + 1)) 𝓘(ℂ, E) ψ x) :
    let B := nativeDiscChartField Θ ψ x
    (∀ v w, B v w = B w v) ∧ (∀ v, 0 ≤ B v v) ∧
      (∀ v w, B (complexJ (n + 1) v) (complexJ (n + 1) w) = B v w) := by
  intro B
  let e := mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x
  refine ⟨fun v w => Θ.twistedBilinear_symm J canonicalRealTangentJ_sq hΘ.1 (ψ x)
    (e v) (e w), ?_, ?_⟩
  · intro v
    exact (hΘ.2 (ψ x) (e v)).trans_eq (chart_field_apply Θ ψ x v v).symm
  intro v w
  dsimp only [B]
  rw [chart_field_apply, chart_field_apply, patch_J ψ x hd v, patch_J ψ x hd w]
  exact hΘ.1 (ψ x) (e v) (J (ψ x) (e w))

private def as_tensor {n : ℕ} (G : Semipositive.Field n) (x : Model (n + 1)) :
    TangentSpace 𝓘(ℝ, Model (n + 1)) x →L[ℝ] TangentSpace 𝓘(ℝ, Model (n + 1)) x →L[ℝ] ℝ :=
  G x

private def make_local {n : ℕ} (U : TopologicalSpace.Opens (Model (n + 1)))
    (G : Semipositive.Field n) (hs : ContDiffOn ℝ ∞ G U)
    (hsym : ∀ x ∈ (U : Set (Model (n + 1))), ∀ v w, G x v w = G x w v)
    (hp : ∀ x ∈ (U : Set (Model (n + 1))), ∀ v, v ≠ 0 → 0 < G x v v) :
    LocalMetric n U where
  inner := as_tensor G
  symm x hx := hsym x hx
  pos x hx := hp x hx
  contMDiffOn := by
    intro x hx
    rw [contMDiffWithinAt_section]
    refine (hs x hx).contMDiffWithinAt.congr_of_mem ?_ hx
    intro y _
    ext v w
    rw [BilinearForm.trivializationAt_apply]
    · simp only [TangentBundle.symmL_model_space]
      rfl
    · exact Set.mem_univ y

omit [FiniteDimensional ℂ E] in
/-- Obtain both fields by the same construction. Only the metric
requires injectivity, which gives positivity in every direction. -/
theorem native_disc_chart_tensors (h : SmoothRiemannianMetric II M) :
    nativeDiscChartTensorsContract h := by
  intro hh Θ ht n U ψ hs hd
  have hp (x) (hx : x ∈ (U : Set (Model (n + 1)))) := (hd x hx).1
  have hf (x) (hx : x ∈ (U : Set (Model (n + 1)))) := field_properties Θ ht ψ x (hp x hx)
  refine ⟨⟨field_smooth U Θ ψ hs hp, fun x hx => (hf x hx).1,
    fun x hx => (hf x hx).2.1, fun x hx => (hf x hx).2.2⟩, ?_⟩
  let B := canonicalFundamentalForm h
  let G := nativeDiscChartField B ψ
  have hb (x) (hx : x ∈ (U : Set (Model (n + 1)))) :=
    field_properties B (hermitian_reference h hh.1) ψ x (hp x hx)
  have he (x v w) : G x v w = h.inner (ψ x) (mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x v)
      (mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x w) := by
    unfold G B
    rw [chart_field_apply, canonicalFundamentalForm_apply h hh.1, hh.1]
  have hpos (x) (hx : x ∈ (U : Set (Model (n + 1)))) (v) (hv : v ≠ 0) : 0 < G x v v := by
    rw [he]
    exact h.pos _ _ (fun heq => hv ((hd x hx).2
      (heq.trans (_root_.map_zero (mfderiv 𝓘(ℝ, Model (n + 1)) II ψ x)).symm)))
  exact ⟨make_local U G (field_smooth U B ψ hs hp) (fun x hx => (hb x hx).1) hpos,
    fun x hx => (hb x hx).2.2, fun x _ => he x⟩

end DifferentialGeometry.PDE.RicciFlow
end
