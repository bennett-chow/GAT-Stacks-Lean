import IndexTheory.Index.RegularFiberLinear
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RegularFiberIFT
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet

variable {X F Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The original two equations, with their actual induced topology, are the
level represented by the combined equation chart. -/
def jointLevelSetHomeomorph {D : X →L[ℝ] F × Z} {R : F × Z →L[ℝ] X}
    {hR : D.comp R = ContinuousLinearMap.id ℝ (F × Z)} {J : X → F} {g : X → Z}
    (e : OpenPartialHomeomorph X (D.ker × (F × Z)))
    (he : (e : X → D.ker × (F × Z)) = coordinateMap D R hR (fun x => (J x,g x)))
    (y : F × Z) :
    {x : X // x ∈ e.source ∧ J x = y.1 ∧ g x = y.2} ≃ₜ parameterDomain e y := by
  have hset : {x : X | x ∈ e.source ∧ J x = y.1 ∧ g x = y.2} =
      {x : X | x ∈ e.source ∧ (J x,g x) = y} := by
    ext x
    constructor
    · rintro ⟨hx,hjx,hgx⟩
      exact ⟨hx,Prod.ext hjx hgx⟩
    · rintro ⟨hx,hpair⟩
      exact ⟨hx,congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩
  exact (Homeomorph.setCongr hset).trans (levelSetHomeomorph e he y)

/-- A smooth split first equation and a surjective Fredholm literal restricted
second derivative produce an actual finite-dimensional regular-fiber chart.
The restricted right inverse is derived, the dimension is its genuine index,
and both nonlinear equations and the inverse projection identities are outputs.
No right inverse for the restricted or combined derivative is assumed. -/
theorem exists_regular_fiber_chart [CompleteSpace X]
    {J : X → F} {g : X → Z} {s : Set X} (hs : IsOpen s)
    (hJ : ContDiffOn ℝ ∞ J s) (hg : ContDiffOn ℝ ∞ g s)
    {a : X} (ha : a ∈ s) (R0 : F →L[ℝ] X)
    (hR0 : (fderiv ℝ J a).comp R0 = ContinuousLinearMap.id ℝ F)
    (hK : ((fderiv ℝ g a).comp (fderiv ℝ J a).ker.subtypeL).IsFredholm)
    (honto : Function.Surjective ((fderiv ℝ g a).comp (fderiv ℝ J a).ker.subtypeL)) :
    let f := fun x => (J x,g x)
    let D := fderiv ℝ f a
    ∃ R : F × Z →L[ℝ] X,
    ∃ hR : D.comp R = ContinuousLinearMap.id ℝ (F × Z),
      FiniteDimensional ℝ D.ker ∧
      (Module.finrank ℝ D.ker : ℤ) =
        ((fderiv ℝ g a).comp (fderiv ℝ J a).ker.subtypeL).toLinearMap.index ∧
      ∃ e : OpenPartialHomeomorph X (D.ker × (F × Z)),
        (e : X → D.ker × (F × Z)) = coordinateMap D R hR f ∧
        a ∈ e.source ∧ e.source ⊆ s ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        IsOpen (parameterDomain e (f a)) ∧
        kernelProjection D R hR a ∈ parameterDomain e (f a) ∧
        ContDiffOn ℝ ∞ (parametrization e (f a)) (parameterDomain e (f a)) ∧
        Nonempty ({x : X // x ∈ e.source ∧ J x = J a ∧ g x = g a} ≃ₜ
          parameterDomain e (f a)) ∧
        (∀ v ∈ parameterDomain e (f a),
          J (parametrization e (f a) v) = J a ∧
          g (parametrization e (f a) v) = g a ∧
          kernelProjection D R hR (parametrization e (f a) v) = v) ∧
        (∀ x ∈ e.source, J x = J a → g x = g a →
          kernelProjection D R hR x ∈ parameterDomain e (f a) ∧
          parametrization e (f a) (kernelProjection D R hR x) = x) := by
  dsimp only
  let f := fun x => (J x,g x)
  have hdf : fderiv ℝ f a = (fderiv ℝ J a).prod (fderiv ℝ g a) :=
    (((hJ.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hg.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨R,hR,hfinite,hdim⟩ := RegularFiberLinear.exists_combined_regular_data
    (fderiv ℝ J a) (fderiv ℝ g a) R0 hR0 hK honto
  have hR' : (fderiv ℝ f a).comp R = ContinuousLinearMap.id ℝ (F × Z) := by
    rw [hdf]
    exact hR
  have hfinit' : FiniteDimensional ℝ (fderiv ℝ f a).ker := by
    rw [hdf]
    exact hfinite
  have hdim' : (Module.finrank ℝ (fderiv ℝ f a).ker : ℤ) =
      ((fderiv ℝ g a).comp (fderiv ℝ J a).ker.subtypeL).toLinearMap.index := by
    rw [hdf]
    exact hdim
  obtain ⟨e,he,hae,hes,hei⟩ := exists_smooth_coordinateChart hs (hJ.prodMk hg) ha R hR'
  refine ⟨R,hR',hfinit',hdim',e,he,hae,hes,hei,isOpen_parameterDomain e (f a),
    basePoint_mem_parameterDomain e he hae,contDiffOn_parametrization e hei (f a),
    ⟨jointLevelSetHomeomorph e he (f a)⟩,?_,?_⟩
  · intro v hv
    have h := parametrization_equation e he (f a) hv
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h,kernelProjection_parametrization e he (f a) hv⟩
  · intro x hx hjx hgx
    have hfx : f x = f a := Prod.ext hjx hgx
    refine ⟨?_,parametrization_kernelProjection e he hx hfx⟩
    have hm := e.map_source hx
    rw [he] at hm
    change (kernelProjection (fderiv ℝ f a) R hR' x,f x) ∈ e.target at hm
    rw [hfx] at hm
    exact hm

end IndexTheory.Index.RegularFiberIFT
#lint- only unusedArguments simpNF synTaut
