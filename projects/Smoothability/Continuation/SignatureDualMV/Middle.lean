import Continuation.SignatureDualMV.Sequence
import Continuation.SignatureSmoothDualComplex.Naturality

/-! The native dual middle complex is the biproduct of the two original cochain complexes. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  (U V : Opens M)

local notation "D" => TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) ℝ (ModuleCat.of ℝ ℝ)

private def dualMiddleBicone : BinaryBicone ((D).obj (op (smoothChainComplex I U)))
    ((D).obj (op (smoothChainComplex I V))) where
  pt := (D).obj (op (smoothMVMiddleComplex I U V))
  fst := (D).map (smoothMVInl I U V).op
  snd := (D).map (smoothMVInr I U V).op
  inl := (D).map (smoothMVFst I U V).op
  inr := (D).map (smoothMVSnd I U V).op
  inl_fst := by
    refine Eq.trans ?_ ((D).map_id (op (smoothChainComplex I U)))
    simpa only [op_comp, Functor.map_comp, op_id] using
      congrArg (fun f => (D).map f.op) (smoothMVInl_smoothMVFst I U V)
  inl_snd := by
    simpa only [op_comp, Functor.map_comp, op_zero, Functor.map_zero] using
      congrArg (fun f => (D).map f.op) (smoothMVInr_smoothMVFst I U V)
  inr_fst := by
    simpa only [op_comp, Functor.map_comp, op_zero, Functor.map_zero] using
      congrArg (fun f => (D).map f.op) (smoothMVInl_smoothMVSnd I U V)
  inr_snd := by
    refine Eq.trans ?_ ((D).map_id (op (smoothChainComplex I V)))
    simpa only [op_comp, Functor.map_comp, op_id] using
      congrArg (fun f => (D).map f.op) (smoothMVInr_smoothMVSnd I U V)

private def dualMiddleBilimit : (dualMiddleBicone I U V).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change (D).map (smoothMVInl I U V).op ≫ (D).map (smoothMVFst I U V).op +
      (D).map (smoothMVInr I U V).op ≫ (D).map (smoothMVSnd I U V).op = 𝟙 _
    refine Eq.trans ?_ ((D).map_id (op (smoothMVMiddleComplex I U V)))
    simpa only [op_add, op_comp, Functor.map_add, Functor.map_comp, op_id] using
      congrArg (fun f => (D).map f.op) (smoothMVFst_smoothMVInl_add_smoothMVSnd_smoothMVInr I U V))

/-- A functional on pairs of smooth chains is the pair of its two original smooth cochains,
in the order `(U,V)`. -/
def smoothMVDualMiddleIso : (smoothMVDualShortComplex I U V).X₂ ≅
    smoothCochainComplex I U ⊞ smoothCochainComplex I V :=
  biprod.uniqueUpToIso _ _ (dualMiddleBilimit I U V) ≪≫
    biprod.mapIso (smoothCochainDualComplexIso I U).symm (smoothCochainDualComplexIso I V).symm

theorem smoothMVDualMiddleIso_hom_fst :
    (smoothMVDualMiddleIso I U V).hom ≫ biprod.fst =
      (D).map (smoothMVInl I U V).op ≫ (smoothCochainDualComplexIso I U).inv := by
  change (biprod.lift ((D).map (smoothMVInl I U V).op) ((D).map (smoothMVInr I U V).op) ≫
    biprod.map _ _) ≫ biprod.fst = _
  rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
  rfl

theorem smoothMVDualMiddleIso_hom_snd :
    (smoothMVDualMiddleIso I U V).hom ≫ biprod.snd =
      (D).map (smoothMVInr I U V).op ≫ (smoothCochainDualComplexIso I V).inv := by
  change (biprod.lift ((D).map (smoothMVInl I U V).op) ((D).map (smoothMVInr I U V).op) ≫
    biprod.map _ _) ≫ biprod.snd = _
  rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
  rfl

theorem smoothMVDualMiddleIso_inl_inv :
    biprod.inl ≫ (smoothMVDualMiddleIso I U V).inv =
      (smoothCochainDualComplexIso I U).hom ≫ (D).map (smoothMVFst I U V).op := by
  change biprod.inl ≫ biprod.map _ _ ≫
    biprod.desc ((D).map (smoothMVFst I U V).op) ((D).map (smoothMVSnd I U V).op) = _
  rw [biprod.inl_map_assoc, biprod.inl_desc]
  rfl

theorem smoothMVDualMiddleIso_inr_inv :
    biprod.inr ≫ (smoothMVDualMiddleIso I U V).inv =
      (smoothCochainDualComplexIso I V).hom ≫ (D).map (smoothMVSnd I U V).op := by
  change biprod.inr ≫ biprod.map _ _ ≫
    biprod.desc ((D).map (smoothMVFst I U V).op) ((D).map (smoothMVSnd I U V).op) = _
  rw [biprod.inr_map_assoc, biprod.inr_desc]
  rfl

end IndexTheory.DeRham
