import IndexTheory.Index.CurvatureGivenReferenceFamily
import IndexTheory.Index.UniformKernelOrientation
import IndexTheory.Index.CurvatureGlobalOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureCompactOrientation
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Produce a common genuine complex reference on the compact original
regular subset, then construct its globally coherent real kernel orientation
field. The original real W is retained; both rank models and the finite index convention are produced from
the original constant analytic index. Real inverse families are constructed
pointwise from actual curvature augmentation surjectivity. No continuity of
those arbitrary global choices or preexisting family orientation is assumed. -/
theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x, (D x).IsFredholm) (hE : CompleteSpace E)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (ind : ℤ) (hi : ∀ x, (D x).toLinearMap.index = ind)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (K : Set (P × E)) (hK : IsCompact K) (hreg : ∀ x ∈ K, u+x.2≠0 ∧ G x=0) (x₀ : K)
    (honto : ∀ x : K, Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x.val).coprod W.subtypeL)) :
    ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
    ∃ S : K → F →L[ℂ] E × U,
    ∃ hS : ∀ x : K, (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp (S x) = ContinuousLinearMap.id ℂ F,
    ∃ R : K → F →L[ℝ] E × W,
    ∃ hR : ∀ x : K, (((D x.val).restrictScalars ℝ).coprod
      (CurvatureCoefficient.coupling G T3 W x.val)).comp (R x) = ContinuousLinearMap.id ℝ F,
      UniformKernelOrientation.Package
        (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
        U R S hR hS := by
  let : CompleteSpace E := hE
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg := (hpoint x₀.val (hreg x₀.val x₀.property).1 (hreg x₀.val x₀.property).2).1
  have hdreg := CurvatureContinuousStableReference.continuous_complex_on_regular G D u hg
    (fun x hn hz => (hpoint x hn hz).2.1)
  let embed : K → {x : P × E | u+x.2≠0 ∧ G x=0} := fun x => ⟨x.val,hreg x.val x.property⟩
  have hembed : Continuous embed := continuous_subtype_val.subtype_mk _
  have hd : Continuous (fun x : K => D x.val) := hdreg.comp hembed
  let Dr := fun x : K => (D x.val).restrictScalars ℝ
  have hdr : Continuous Dr :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).continuous.comp hd
  obtain ⟨U,hU,hall⟩ := FiniteComplexStabilizer.exists_common_complex_stabilizer (Set.range Dr)
    (by simpa only [Set.image_univ] using isCompact_univ.image hdr)
    (by rintro T ⟨x,rfl⟩; exact isFredholm_realification (D x.val) (hD x.val))
  let : FiniteDimensional ℂ U := hU
  have hxS (x : K) : ∃ S : F →L[ℂ] E × U,
      (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S = ContinuousLinearMap.id ℂ F := by
    obtain ⟨A,hA⟩ := (hall (Dr x) ⟨x,rfl⟩).1
    exact ⟨ComplexRightInverse.complexPart A,ComplexRightInverse.comp_complexPart
      (FiniteComplexStabilizer.complexAugmented U (D x.val)) A hA⟩
  choose S hS using hxS
  obtain ⟨R,hR,hp⟩ := CurvatureGlobalOrientation.of_pointwise_data G D u f₂ L hpoint hD hE hsecond
    ind hi T3 hr hl W K hreg x₀ honto U S hS
  exact ⟨U,hU,S,hS,R,hR,hp⟩
end IndexTheory.Index.CurvatureCompactOrientation
#lint- only unusedArguments simpNF synTaut
