import Continuation.SignatureSmoothHomology.Chains
import TauCeti.Algebra.Homology.LinearYoneda

/-! The original smooth real cochain complex is the linear dual of its smooth chain complex. -/
noncomputable section
open CategoryTheory
open scoped Manifold

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

/-- Degreewise Kronecker evaluation, retaining the actual scalar coefficient object. -/
def smoothCochainDualEquiv (k : ℕ) :
    SmoothCochain I M k ≃ₗ[ℝ] ((smoothChainComplex I M).X k ⟶ ModuleCat.of ℝ ℝ) :=
  (LinearEquiv.ofBijective (kroneckerChain I M k)
    ⟨kroneckerChain_injective k, kroneckerChain_surjective k⟩).trans
    (ModuleCat.homLinearEquiv (M := (smoothChainComplex I M).X k) (N := ModuleCat.of ℝ ℝ)
      (S := ℝ)).symm

/-- Dualizing the chain boundary gives exactly the original smooth coboundary. -/
def smoothCochainDualComplexIso : smoothCochainComplex I M ≅
    (smoothChainComplex I M).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (smoothCochainDualEquiv I M k).toModuleIso)
    fun i j hij => by
      have hj : i + 1 = j := hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, TauCeti.ChainComplex.linearYonedaObj_d_apply,
        smoothChainComplex_d, smoothCochainComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (kroneckerChain_smoothCoboundary i g z).symm

/-- The forward comparison sends a smooth cochain to its original evaluation on each chain. -/
theorem smoothCochainDualComplexIso_hom_f_apply (k : ℕ) (g : SmoothCochain I M k)
    (z : SmoothChain I M k) :
    ((smoothCochainDualComplexIso I M).hom.f k g : (smoothChainComplex I M).X k ⟶
      ModuleCat.of ℝ ℝ).hom z = kroneckerChain I M k g z := rfl

/-- Evaluation at a simplex retains its actual real coefficient. -/
theorem smoothCochainDualComplexIso_hom_f_single (k : ℕ) (g : SmoothCochain I M k)
    (σ : SmoothSimplex I M k) (a : ℝ) :
    ((smoothCochainDualComplexIso I M).hom.f k g : (smoothChainComplex I M).X k ⟶
      ModuleCat.of ℝ ℝ).hom (Finsupp.single σ a) = a * g σ :=
  kroneckerChain_single k g σ a

end IndexTheory.DeRham
