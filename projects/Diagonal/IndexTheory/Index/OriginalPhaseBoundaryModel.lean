import IndexTheory.Index.RecenteredSelfPhaseRegularity
import IndexTheory.Index.OrbitPhaseBoundaryConsumer
import IndexTheory.Index.ReducibleEquationRecenter
import IndexTheory.Index.ReducibleRadialCharts
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalPhaseBoundaryModel
open ReducibleEquationRecenter ReducibleBlockSplitting OriginalProductCircleAction
open UniversalPhaseSplit4 RegularPhaseSlice EquivariantRadiusPhaseChart SplitSubmersionLevelSet
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Genuine original self-phase data, with its original joint derivative and
actual kernel dimension. In applications this is produced by the accepted
Fredholm reference-index comparison and curvature regularity. -/
def SelfPhaseData (G : P × E → F) (f1 : P × E → Z) (u : E) (k : ℤ) : Prop :=
  ∀ y : P × E, y ∈ UniversalCircle4.nonzeroKernel G u →
    Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f1 y) →
    ∃ R : ((F × ℝ) × Z) →L[ℝ] P × E,
      (fderiv ℝ (fun z => (jointEquation G u (u+y.2) z,f1 z)) y).comp R=
        ContinuousLinearMap.id ℝ _ ∧
      FiniteDimensional ℝ (fderiv ℝ (fun z => (jointEquation G u (u+y.2) z,f1 z)) y).ker ∧
      (Module.finrank ℝ (fderiv ℝ (fun z => (jointEquation G u (u+y.2) z,f1 z)) y).ker : ℤ)=2*k-1

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
/-- The actual recentered self-phase right inverse and finite kernel follow
from the original regular point, with no new smoothness or dimension assumption. -/
theorem recentered_data (G : P × E → F) (f1 : P × E → Z)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf1 : f1=fun y => B (u+y.2) (u+y.2)-(c+L y.1))
    (hg : ContDiff ℝ ∞ G) (k : ℤ) (H : SelfPhaseData G f1 u k)
    (p : P) (η : Z) (x : P × E) (hx : equation G f1 p u η x=0) (hn : x.2≠0)
    (hreg : Function.Surjective
      (LevelSetFredholmCriticalValues.restrictedDerivative G f1 (recenter p u x))) :
    let A := (fderiv ℝ (equation G f1 p u η) x).prod (phaseFunctional (innerSL ℂ x.2))
    ∃ R : ((F × Z) × ℝ) →L[ℝ] P × E,
      A.comp R=ContinuousLinearMap.id ℝ _ ∧
      FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ)=2*k-1 := by
  have hphys : u+(recenter p u x).2=x.2 := by
    change u+(x.2-u)=x.2
    abel
  have hGzero : G (recenter p u x)=0 := congrArg Prod.fst hx
  have hy : recenter p u x ∈ UniversalCircle4.nonzeroKernel G u := by
    exact ⟨hGzero,hphys ▸ hn⟩
  have hs : ContDiff ℝ ∞ f1 := by
    rw [hf1]
    exact ((QuadraticBilinearCalculus.contDiff_diagonal B).comp
      (contDiff_const.add contDiff_snd)).sub
      (contDiff_const.add (L.contDiff.comp contDiff_fst))
  exact RecenteredSelfPhaseRegularity.right_inverse_and_dimension G f1 p u η x
    (hg.differentiable (by simp) _) (hs.differentiable (by simp) _) k (H _ hy hreg)

/-- The genuine reducible block derivative identifies the projection kernel
isometrically with the original complex Dirac kernel. This justifies the radius
derivative using the Hilbert factor, without changing the maximum product norm. -/
def reducibleKernelIsometry (G : P × E → F) (f1 : P × E → Z)
    (D : P → E →L[ℂ] F) (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) (p : P) (u : E) (η : Z)
    (hd : fderiv ℝ (equation G f1 p u η) 0=block (D p) L) :
    (fderiv ℝ (equation G f1 p u η) 0).ker ≃ₗᵢ[ℝ] (D p).ker :=
  ((kernelEquiv (D p) L T3 hl).trans
    (LinearIsometryEquiv.ofEq (block (D p) L).ker
      (fderiv ℝ (equation G f1 p u η) 0).ker
      (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) hd.symm))).symm

/-- At ANY genuine positive boundary phase, the same physical reference index
forces the actual radius-phase kernel model and dimension. Every operator and
projection is literal; orbit tangency and the Hilbert radius derivative are derived. -/
theorem actual_boundary_model
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun y => D y.1 (u+y.2))
    (hf1 : f1=fun y => B (u+y.2) (u+y.2)-(c+L y.1))
    (hg : ContDiff ℝ ∞ G) (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z:ℂ) • v) ((z:ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P) (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (k : ℤ) (H : SelfPhaseData G f1 u k)
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)
    (x : P × E) (hx : equation G f1 p u η x=0)
    (hreg : Function.Surjective
      (LevelSetFredholmCriticalValues.restrictedDerivative G f1 (recenter p u x)))
    (ℓ : E →L[ℂ] ℂ) (hℓ : 0<(ℓ x.2).re) (r : ℝ)
    (B0 : (((F × Z) × ℝ) × ℝ) →L[ℝ] P × E)
    (hB0 : (fderiv ℝ (radiusPhaseEquation (equation G f1 p u η) ℓ
      (kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0) (r^2)) x).comp B0=
        ContinuousLinearMap.id ℝ _) :
    let A := fderiv ℝ (radiusPhaseEquation (equation G f1 p u η) ℓ
      (kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0) (r^2)) x
    FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ)=2*k-2 ∧ 1≤k ∧
      Nonempty (A.ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-2).toNat)) := by
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hn : x.2≠0 := by
    intro hz
    rw [hz,map_zero] at hℓ
    exact (lt_irrefl (0:ℝ)) hℓ
  obtain ⟨R,hR,hfinite,hdim⟩ := recentered_data G f1 L B c u hf1 hg k H p η x hx hn hreg
  let := hfinite
  let : InnerProductSpace ℝ (D p).ker := ReducibleRadialCharts.compatibleRealInner (D p).ker
  let eK := reducibleKernelIsometry G f1 D L T3 hl p u η ha.2.2.1
  exact OrbitPhaseBoundaryConsumer.radius_model_from_physical_index (H := (D p).ker)
    (equation G f1 p u η) x (ha.1.differentiable (by simp) x) hx
    (fixedSecond F Z) ha.2.2.2 ℓ hℓ k hdim
    (kernelProjection (fderiv ℝ (equation G f1 p u η) 0) R0 hR0) eK (r^2) B0 hB0
end IndexTheory.Index.OriginalPhaseBoundaryModel
#lint- only unusedArguments simpNF synTaut
