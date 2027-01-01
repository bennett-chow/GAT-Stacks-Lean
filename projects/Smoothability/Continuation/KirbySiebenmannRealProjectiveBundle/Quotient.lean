import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! Quotient topology on the actual real projectivization and continuity in external parameters. -/
noncomputable section
open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization
variable {E F P : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [TopologicalSpace P]

/-- The ordinary real projectivization carries the quotient topology of its nonzero vectors. -/
instance instRealTopologicalSpace : TopologicalSpace (ℙ ℝ E) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℝ) inferInstance

private def scaleNonzero [ContinuousConstSMul ℝ E] (a : ℝˣ) :
    {x : E // x ≠ 0} ≃ₜ {x : E // x ≠ 0} :=
  (Homeomorph.smulOfNeZero (a : ℝ) a.ne_zero).subtype fun x => by
    change x ≠ 0 ↔ (a : ℝ) • x ≠ 0
    simp [a.ne_zero]

/-- The actual map sending a nonzero vector to its line is a continuous open quotient. -/
theorem isOpenQuotientMap_real_mk' [ContinuousConstSMul ℝ E] :
    IsOpenQuotientMap (Projectivization.mk' ℝ : {v : E // v ≠ 0} → ℙ ℝ E) := by
  refine ⟨fun l => ⟨⟨l.rep, l.rep_nonzero⟩, l.mk_rep⟩, continuous_coinduced_rng, ?_⟩
  intro U hU
  change IsOpen ((Projectivization.mk' ℝ) ⁻¹' ((Projectivization.mk' ℝ) '' U))
  have h : (Projectivization.mk' ℝ) ⁻¹' ((Projectivization.mk' ℝ) '' U) =
      ⋃ a : ℝˣ, (scaleNonzero (E := E) a) '' U := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff ℝ x.val y.val x.property y.property).mp he.symm
      exact mem_iUnion.mpr ⟨a, y, hy, Subtype.ext ha⟩
    · intro hx
      obtain ⟨a, y, hy, he⟩ := mem_iUnion.mp hx
      exact ⟨y, hy, ((mk_eq_mk_iff ℝ x.val y.val x.property y.property).mpr
        ⟨a, congrArg Subtype.val he⟩).symm⟩
  rw [h]
  exact isOpen_iUnion fun a => (scaleNonzero a).isOpenMap _ hU

/-- An externally parameterized family of injective real linear maps induces a jointly
continuous family of maps on the original projective lines. -/
theorem continuous_map_real_family [ContinuousConstSMul ℝ E] (A : P → E →ₗ[ℝ] F)
    (hA : ∀ p, Function.Injective (A p)) (hc : Continuous (fun z : P × E => A z.1 z.2)) :
    Continuous (fun z : P × ℙ ℝ E => Projectivization.map (A z.1) (hA z.1) z.2) := by
  let q := Projectivization.mk' ℝ (V := E)
  have hq : IsOpenQuotientMap (Prod.map (id : P → P) q) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_real_mk'
  apply hq.isQuotientMap.continuous_iff.mpr
  let v (z : P × {x : E // x ≠ 0}) : F := A z.1 z.2.val
  have hv (z : P × {x : E // x ≠ 0}) : v z ≠ 0 :=
    fun he => z.2.property (hA z.1 (he.trans (map_zero (A z.1)).symm))
  have hcv : Continuous v :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact (continuous_coinduced_rng (f := Projectivization.mk' ℝ (V := F))).comp (hcv.subtype_mk hv)

end Projectivization
