import IndexTheory.Donaldson.IntegralEvaluation
import IndexTheory.SpinCIndex.Applications.FiniteQuotientRetraction
import IndexTheory.SpinCIndex.Applications.IntegralCapFiniteness

/-!
# Torsion kernel of the original degree-two integral evaluation

The evaluation map is Pro's actual normalized cap/augmentation map on the
original integral singular (co)homology. Finite generation of actual H1
suffices to show its kernel is torsion; H1 need not vanish and may have both
free and torsion summands. The compact four-manifold specialization derives
finite generation from the supplied original fundamental class.

The proof gives an actual integer multiple which is a coboundary. It uses
the scaled-extension lemma for boundaries inside one-cycles, together with
Pro's retraction of singular one-cycles inside the free singular chains.
No integral Chern class, index, real comparison map or orientation calibration
is assumed or constructed. Original owner modules are reused unchanged.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace IndexTheory.SpinCIndex.IntegralEvaluationTorsion
universe u

local instance (priority := 2000) submoduleIntModule
    {A : Type*} [AddCommGroup A] [Module ℤ A] (P : Submodule ℤ A) :
    Module ℤ P := P.module

local instance (priority := 2000) quotientIntModule
    {A : Type*} [AddCommGroup A] [Module ℤ A] (P : Submodule ℤ A) :
    Module ℤ (A ⧸ P) := Submodule.Quotient.module P

variable {X : Type u} [TopologicalSpace X]

/-- Finite generation of actual H1 makes the original integral evaluation kernel torsion. -/
theorem evaluation_two_kernel_torsion [Module.Finite ℤ (integralSingularHomology 1 X)]
    (a : IntegralH2 X) (ha : capEvaluationLinearMap 2 a = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • a = 0 := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) a
  let f : integralSingularCochain 2 X := φ.val
  have heval (z : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
      f z.val = 0 := by
    apply ULift.ext
    have h := LinearMap.congr_fun ha (moduleHomologyClass ((integralSingularChains X).sc 2) z)
    change capEvaluation 2 _ _ = 0 at h
    erw [capEvaluation_class 2 φ z] at h
    exact h
  let Z₁ := integralSingularCycles 0 X
  let b := integralSingularBoundaryToCycles 0 X
  let P := b.range
  let : Module.Finite ℤ (Z₁ ⧸ P) :=
    Module.Finite.equiv ((integralSingularHomologyCycleEquiv 0 X).toIntLinearEquiv
      (modM := (integralSingularHomology 1 X).isModule)
      (modM₂ := Submodule.Quotient.module P))
  have hker : b.ker ≤ f.ker := by
    intro c hc
    apply heval ⟨c, ?_⟩
    change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c = 0
    rw [ChainComplex.next_nat_succ]
    exact congrArg Subtype.val hc
  let l : P →ₗ[ℤ] integralSingularCoefficients.{u} :=
    (b.ker.liftQ f hker).comp b.quotKerEquivRange.symm.toLinearMap
  have hl (c : (integralSingularChains X).X 2) :
      l ⟨b c, ⟨c, rfl⟩⟩ = f c := by
    have he : b.quotKerEquivRange.symm ⟨b c, ⟨c, rfl⟩⟩ = b.ker.mkQ c :=
      b.quotKerEquivRange.symm_apply_apply (b.ker.mkQ c)
    change (b.ker.liftQ f hker) (b.quotKerEquivRange.symm ⟨b c, ⟨c, rfl⟩⟩) = _
    rw [he]
    rfl
  obtain ⟨n, hn, ψ, hψ⟩ := FiniteQuotientRetraction.exists_scaled_extension P l
  obtain ⟨r, hr⟩ := exists_kernel_retraction ((integralSingularChains X).d 1 0).hom
  let ψ₁ : integralSingularCochain 1 X := ψ.comp r
  have hδ : integralSingularCoboundary X 1 2 ψ₁ = n • f := by
    apply LinearMap.ext
    intro c
    change ψ (r ((integralSingularChains X).d 2 1 c)) = n • f c
    have hrb : r ((integralSingularChains X).d 2 1 c) = b c := hr (b c)
    rw [hrb]
    have h := LinearMap.congr_fun hψ ⟨b c, ⟨c, rfl⟩⟩
    change ψ (b c) = n • l ⟨b c, ⟨c, rfl⟩⟩ at h
    rw [h, hl]
  refine ⟨n, hn, ?_⟩
  change (n • moduleHomologyClass ((integralSingularCochains X).sc 2) φ :
    ((integralSingularCochains X).sc 2).homology) = 0
  rw [← map_zsmul]
  apply (moduleHomologyClass_eq_zero_iff ((integralSingularCochains X).sc 2) (n • φ)).mpr
  let e := (integralSingularCochains X).xPrevIso (i := 1) (j := 2) rfl
  refine ⟨e.inv ψ₁, ?_⟩
  change (integralSingularCochains X).dTo 2 (e.inv ψ₁) = (n • φ).val
  erw [(integralSingularCochains X).dTo_eq (i := 1) rfl]
  change integralSingularCoboundary X 1 2 (e.hom (e.inv ψ₁)) = (n • φ).val
  have he : e.hom (e.inv ψ₁) = ψ₁ := ConcreteCategory.congr_hom e.inv_hom_id ψ₁
  rw [he]
  exact hδ

/-- The supplied fundamental class discharges the H1 finiteness input in dimension four. -/
theorem evaluation_two_kernel_torsion4
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (a : IntegralH2 M) (ha : capEvaluationLinearMap 2 a = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • a = 0 := by
  let : Module.Finite ℤ (integralSingularHomology 1 M) :=
    IntegralCapFiniteness.integralHomologyOne_finite4 u hu
  exact evaluation_two_kernel_torsion a ha

end IndexTheory.SpinCIndex.IntegralEvaluationTorsion
