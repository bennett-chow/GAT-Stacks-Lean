/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.Divergence
import DifferentialGeometry.Tensor.Exterior.ZeroForm

/-! Conversion from a three-form to its genuine smooth flux vector in an oriented
orthonormal four-frame, with application to the local Chern transgression. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
open DifferentialGeometry.DifferentialForm Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

private def tripleValue (α : DifferentialForm I M 3) (Y : Fin 3 → Sec) : C^∞⟮I,M;ℝ⟯ :=
  let f := insertion (Y 2) (insertion (Y 1) (insertion (Y 0) α))
  ⟨toFunction f,contMDiff_toFunction f⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem tripleValue_apply (α : DifferentialForm I M 3) (Y : Fin 3 → Sec) (x : M) :
    tripleValue α Y x = α x (fun i => Y i x) := by
  change α x (Fin.cons (Y 0 x) (Fin.cons (Y 1 x) (Fin.cons (Y 2 x) _))) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The vector dual to a three-form by contraction into the oriented metric volume. -/
def fluxOfForm (F : OrthonormalFourFrame g) (α : DifferentialForm I M 3) : Sec :=
  ∑ i : Fin 4, (-1 : ℝ)^i.val • smoothSmul (tripleValue α (i.removeNth F.field))
    (tripleValue α (i.removeNth F.field)).contMDiff (F.field i)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem flux_coordinate (F : OrthonormalFourFrame g) (α : DifferentialForm I M 3)
    (x : M) (i : Fin 4) :
    (F.basis x).repr (F.fluxOfForm α x) i = (-1 : ℝ)^i.val * α x (i.removeNth (F.basis x)) := by
  rw [fluxOfForm, ContMDiffSection.finset_sum_apply]
  change ((F.basis x).repr (∑ j : Fin 4, (-1 : ℝ)^j.val •
    ((tripleValue α (j.removeNth F.field) x) • (F.field j x)))) i = _
  simp only [_root_.map_sum, Finsupp.finsetSum_apply, _root_.map_smul, Finsupp.smul_apply,
    smul_eq_mul,tripleValue_apply]
  simp only [← F.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Nat.reduceAdd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, mul_eq_mul_left_iff, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, ne_eq,
    Fin.val_eq_zero_iff, Fin.isValue, false_and, or_false]
  congr 1
  funext k
  exact (F.basis_apply x (i.succAbove k)).symm

private theorem omitted_basis_ext {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (b : Module.Basis (Fin 4) ℝ T) (α β : T [⋀^Fin 3]→L[ℝ] ℝ)
    (h : ∀ i : Fin 4, α (i.removeNth b) = β (i.removeNth b)) : α = β := by
  classical
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro s hs
  have hnot : ¬Function.Surjective s := fun he => by
    have hc := Fintype.card_le_of_surjective _ he
    norm_num at hc
  obtain ⟨i,hi⟩ := not_forall.mp hnot
  choose t ht using fun k => Fin.exists_succAbove_eq (show s k ≠ i from fun he => hi ⟨k,he⟩)
  have htinj : Function.Injective t := fun a c he =>
    hs ((ht a).symm.trans ((congrArg i.succAbove he).trans (ht c)))
  let σ := Equiv.ofBijective t (Finite.injective_iff_bijective.mp htinj)
  have he : (fun k => b (s k)) = i.removeNth b ∘ σ := by
    funext k; change b (s k) = b (i.succAbove (t k)); rw [ht k]
  rw [he,AlternatingMap.map_perm,AlternatingMap.map_perm]
  exact congrArg _ (h i)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- The volume contraction of the constructed vector recovers the entire three-form. -/
theorem insertion_fluxOfForm (F : OrthonormalFourFrame g) (α : DifferentialForm I M 3) :
    insertion (F.fluxOfForm α) F.volumeForm = α := by
  apply ContMDiffSection.ext
  intro x
  apply omitted_basis_ext (F.basis x)
  intro i
  let b := F.basis x
  let w := F.fluxOfForm α x
  change F.volumeForm x (Fin.cons w (i.removeNth b)) = α x (i.removeNth b)
  rw [F.volumeForm_apply]
  change b.det (Matrix.vecCons w (i.removeNth b)) = _
  rw [← b.det.neg_one_pow_smul_map_insertNth,Fin.insertNth_removeNth,basis_det_update]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  change (-1 : ℝ)^i.val * (F.basis x).repr (F.fluxOfForm α x) i = _
  rw [F.flux_coordinate, ← mul_assoc, ← mul_pow]
  norm_num
  rfl

/-- A smooth Chern flux vector exists on the frame domain, and its actual divergence
is the negative normalized Euler curvature density of the original metric. -/
theorem divergence_angularFlux [I.Boundaryless] (F : OrthonormalFourFrame g)
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    divergenceG g (F.fluxOfForm F.boundaryForm) x = -eulerCurvatureDensity g x :=
  F.divergence_of_angular_flux hdim _ (F.insertion_fluxOfForm _) x

end DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
