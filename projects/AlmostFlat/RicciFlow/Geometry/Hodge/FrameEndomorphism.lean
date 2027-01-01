/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorProjection
import RicciFlow.Geometry.Hodge.FrameOneForm
import DifferentialGeometry.Geometry.Connection.HomBundle.General

/-! # An actual endomorphism synthesized from smooth one-form components

The output frame reconstructs a smooth endomorphism. In a parallel frame its
induced derivative is the ordinary derivative of the scalar coefficients.
Alternation subtracts the actual torsion action from the exterior derivatives
of the scalar components; the sign is derived from the genuine Cartan formula.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm HomConnectionGen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι]

/-- The actual smooth tangent endomorphism with the supplied scalar one-form
components in the supplied smooth output fields. -/
def frameEndomorphism
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : ι → DifferentialForm I M 1) :
    Cₛ^∞⟮I; E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)⟯ := by
  refine ⟨fun x => ∑ a, (toCotangent (α a) x).smulRight (X a x), ?_⟩
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y
  have hs (a : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun x => toCotangent (α a) x (Y x)) :=
    by
      simpa only [toCotangent_apply] using
        contMDiff_apply_smooth_fields (α a) (fun _ : Fin 1 => Y)
  have h := ContMDiff.sum_section (fun a (_ : a ∈ Finset.univ) =>
    (hs a).smul_section (X a).contMDiff)
  simpa only [sum_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, Pi.smul_apply'] using h

theorem frameEndomorphism_apply
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : ι → DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    frameEndomorphism X α x v = ∑ a, toCotangent (α a) x v • X a x := by
  change (∑ a, (toCotangent (α a) x).smulRight (X a x)) v = _
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]

private theorem hom_frameEndomorphism_apply
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hD : ∀ i x, D (X i) x = 0) (α : ι → DifferentialForm I M 1)
    (i j : ι) (x : M) :
    (homBundleCovariantDerivativeGen I M E (TangentSpace I)
      E (TangentSpace I) D D (frameEndomorphism X α) x (X i x)) (X j x) =
      ∑ a, directionalDerivative (X i) (oneFormCoefficient g X (α a) j) x • X a x := by
  rw [homBundleCovariantDerivativeGen_apply, hD]
  simp only [_root_.zero_apply, map_zero, sub_zero]
  let A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ]
      TangentSpace I x →L[ℝ] TangentSpace I x :=
    { toFun Z := D Z x
      map_add' Z W := D.isCovariantDerivativeOnUniv.add
        Z.mdifferentiableAt W.mdifferentiableAt (Set.mem_univ x)
      map_smul' a Z := D.isCovariantDerivativeOnUniv.smul_const
        a Z.mdifferentiableAt (Set.mem_univ x) }
  let Z (a : ι) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => oneFormCoefficient g X (α a) j y • X a y,
      (oneFormCoefficient g X (α a) j).contMDiff.smul_section (X a).contMDiff⟩
  have he : (fun y => frameEndomorphism X α y (X j y)) =
      (∑ a, Z a : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
    funext y
    rw [frameEndomorphism_apply]
    change _ = (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I) (∑ a, Z a)) y
    rw [map_sum]
    simp only [Finset.sum_apply, Z, toCotangent_apply, oneFormCoefficient_apply]
    rfl
  rw [he]
  change (A (∑ a, Z a)) (X i x) = _
  rw [map_sum, sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change D (fun y => oneFormCoefficient g X (α a) j y • X a y) x (X i x) = _
  have hl := D.isCovariantDerivativeOnUniv.leibniz (X a).mdifferentiableAt
    (oneFormCoefficient g X (α a) j).mdifferentiableAt (Set.mem_univ x)
  have hl' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (X i x)) hl
  simp only [hD, smul_zero, zero_add, ContinuousLinearMap.smulRight_apply] at hl'
  convert hl' using 1
  congr 2

variable [I.Boundaryless]

/-- The actual induced endomorphism derivative alternation equals the
synthesized ordinary exterior derivative minus the endomorphism applied to
actual torsion. This is the form-to-gauge correction identity. -/
theorem alternating_hom_frameEndomorphism
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (hD : ∀ i x, D (X i) x = 0) (α : ι → DifferentialForm I M 1)
    (x : M) (v w : TangentSpace I x) :
    (homBundleCovariantDerivativeGen I M E (TangentSpace I)
      E (TangentSpace I) D D (frameEndomorphism X α) x v) w -
    (homBundleCovariantDerivativeGen I M E (TangentSpace I)
      E (TangentSpace I) D D (frameEndomorphism X α) x w) v =
      frameTensor X (fun a => exteriorDerivative (α a)) x v w -
        frameEndomorphism X α x (D.torsion x v w) := by
  let A := homBundleCovariantDerivativeGen I M E (TangentSpace I)
    E (TangentSpace I) D D (frameEndomorphism X α) x
  let B := (compL ℝ _ _ _ (frameEndomorphism X α x)).comp (D.torsion x)
  have he : A - A.flip = frameTensor X (fun a => exteriorDerivative (α a)) x - B := by
    let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
    have hb (i : ι) : b i = X i x := IsLocalFrameOn.toBasisAt_coe ..
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change A (b i) (b j) - A (b j) (b i) = _
    rw [hb, hb]
    change A (X i x) (X j x) - A (X j x) (X i x) =
      frameTensor X (fun a => exteriorDerivative (α a)) x (X i x) (X j x) -
        frameEndomorphism X α x (D.torsion x (X i x) (X j x))
    rw [show A = _ from rfl, hom_frameEndomorphism_apply g D X hD,
      hom_frameEndomorphism_apply g D X hD, frameTensor_apply, frameEndomorphism_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← sub_smul, ← sub_smul]
    congr 1
    rw [exteriorDerivative_one_apply_frame g X,
      bracket_eq_neg_torsion_of_parallel D X hD, map_neg]
    ring
  exact congrArg (fun C : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x =>
    C v w) he

end DifferentialGeometry.Geometry.Hodge.Frame
