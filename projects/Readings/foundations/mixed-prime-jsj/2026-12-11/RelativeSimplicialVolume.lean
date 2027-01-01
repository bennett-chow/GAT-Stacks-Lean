/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/- The degree inequality for the real relative
simplicial seminorm. The representatives are actual finite singular chains in
the native relative homology of a pair. DifferentialGeometry at bafefb7c. -/
import DifferentialGeometry.Topology.Homology.FieldPathCones
import DifferentialGeometry.Topology.Homology.Relative.Map
import DifferentialGeometry.Topology.Homology.Reduced

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology DifferentialGeometry.Homology
open DifferentialGeometry.Topology

namespace RicciFlow.Geometrization.SimplicialVolume

abbrev coeff := ModuleCat.of ℝ ℝ
abbrev simplex (X : TopCat.{0}) (n : ℕ) := integralSingularSimplex n X
abbrev expression (X : TopCat.{0}) (n : ℕ) := List (ℝ × simplex X n)
abbrev absolute (X : TopCat.{0}) := fieldSingularChains (k := ℝ) (X := X)
abbrev relative (X : TopCat.{0}) (s : Set X) := relativeChainComplex X s coeff
abbrev homology (X : TopCat.{0}) (s : Set X) (n : ℕ) := relativeHomology X s coeff n

variable {X Y : TopCat.{0}} {s : Set X} {t : Set Y} {n : ℕ}

/-- Evaluate a finite list of weighted genuine singular simplices, allowing
cancellation of repeated simplices. -/
def chain : expression X n → (absolute X).X n
  | List.nil => 0
  | List.cons (a,σ) rest => a • fieldSimplexChain n σ + chain rest

def mass : expression X n → ℝ
  | List.nil => 0
  | List.cons (a,_) rest => |a| + mass rest

private theorem mass_nonneg (c : expression X n) : 0 ≤ mass c := by
  induction c with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (abs_nonneg a.1) ih

private theorem chain_append (c d : expression X n) : chain (c ++ d) = chain c + chain d := by
  induction c with
  | nil => simp [chain]
  | cons a c ih => simp [chain,ih,add_assoc]

private theorem mass_append (c d : expression X n) : mass (c ++ d) = mass c + mass d := by
  induction c with
  | nil => simp [mass]
  | cons a c ih => simp [mass,ih,add_assoc]

private def scale (r : ℝ) (c : expression X n) : expression X n :=
  c.map (fun a => (r*a.1,a.2))

private theorem chain_scale (r : ℝ) (c : expression X n) : chain (scale r c) = r • chain c := by
  induction c with
  | nil => simp [scale,chain]
  | cons a c ih => simpa [scale,chain,smul_add,mul_smul] using congrArg (fun v => r • a.1 • fieldSimplexChain n a.2 + v) ih

private theorem mass_scale (r : ℝ) (c : expression X n) : mass (scale r c) = |r| * mass c := by
  induction c with
  | nil => simp [scale,mass]
  | cons a c ih => simpa [scale,mass,abs_mul,mul_add] using congrArg (fun v => |r| * |a.1| + v) ih

private theorem chain_surjective (u : (absolute X).X n) : ∃ c : expression X n, chain c = u := by
  let E : Submodule ℝ ((absolute X).X n) := {
    carrier := {v | ∃ c : expression X n, chain c = v}
    zero_mem' := ⟨[],rfl⟩
    add_mem' := by rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩; exact ⟨c++d,chain_append c d⟩
    smul_mem' := by rintro r _ ⟨c,rfl⟩; exact ⟨scale r c,chain_scale r c⟩ }
  have h : E = ⊤ := by
    apply top_unique
    rw [← (fieldSingularChainBasis (k := ℝ) (X := X) n).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    exact ⟨[(1,σ)],by simp [chain,fieldSingularChainBasis_apply]⟩
  exact (show u ∈ E by rw [h]; trivial)

/-- The native projection of the expression is a cycle representing this
specific relative homology class. -/
def Represents (c : expression X n) (α : homology X s n) : Prop :=
  ∃ z : (relative X s).cycles n,
    (relativeProjection X s coeff).f n (chain c) = (relative X s).iCycles n z ∧
    (relative X s).homologyπ n z = α

private theorem represents_exists (α : homology X s n) : ∃ c : expression X n, Represents c α := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((relative X s).homologyπ n)).mp inferInstance α
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective ((relativeProjection X s coeff).f n)).mp
    (inferInstanceAs (Epi ((cokernel.π (relativeInclusion X s coeff)).f n))) ((relative X s).iCycles n z)
  obtain ⟨c,rfl⟩ := chain_surjective u
  exact ⟨c,z,hu,hz⟩

private def push (f : X ⟶ Y) (c : expression X n) : expression Y n :=
  c.map (fun a => (a.1,(TopCat.toSSet.map f).app _ a.2))

private theorem mass_push (f : X ⟶ Y) (c : expression X n) : mass (push f c) = mass c := by
  induction c with
  | nil => rfl
  | cons a c ih => simpa [push,mass] using congrArg (fun v => |a.1|+v) ih

private theorem simplex_push (f : X ⟶ Y) (σ : simplex X n) :
    (((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map f).f n (fieldSimplexChain n σ) =
      fieldSimplexChain n ((TopCat.toSSet.map f).app _ σ) := by
  exact ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) (TopCat.toSSet.map f) coeff σ) (1:ℝ)

private theorem chain_push (f : X ⟶ Y) (c : expression X n) :
    (((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map f).f n (chain c) = chain (push f c) := by
  induction c with
  | nil => simp [chain,push]
  | cons a c ih => simpa [chain,push,map_add,map_smul,simplex_push] using
        (congrArg (fun v => a.1 • fieldSimplexChain n ((TopCat.toSSet.map f).app _ a.2) + v) ih)

private theorem Represents.push {c : expression X n} {α : homology X s n} (h : Represents c α)
    (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    Represents (SimplicialVolume.push f c) (relativeHomologyMap coeff f hf n α) := by
  obtain ⟨z,hz,rfl⟩ := h
  let m := relativeChainMap coeff f hf
  refine ⟨HomologicalComplex.cyclesMap m n z,?_,?_⟩
  · have hp := ConcreteCategory.congr_hom (congrArg (fun g => HomologicalComplex.Hom.f g n)
      (relativeProjection_chainMap coeff f hf)) (chain c)
    have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m n) z
    change (relativeProjection Y t coeff).f n (chain (SimplicialVolume.push f c)) = _
    rw [← chain_push]
    exact hp.symm.trans ((congrArg (m.f n) hz).trans hi.symm)
  · exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m n) z).symm

private theorem Represents.scale {c : expression X n} {α : homology X s n} (h : Represents c α)
    (r : ℝ) : Represents (SimplicialVolume.scale r c) (r • α) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨r • z,by rw [chain_scale,map_smul,map_smul,hz],((relative X s).homologyπ n).hom.map_smul r z⟩

private theorem Represents.append {c d : expression X n} {α β : homology X s n}
    (h : Represents c α) (k : Represents d β) : Represents (c++d) (α+β) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := k
  exact ⟨z+w,by rw [chain_append,map_add,map_add,hz,hw],((relative X s).homologyπ n).hom.map_add z w⟩

private def masses (α : homology X s n) : Set ℝ := {r | ∃ c : expression X n, Represents c α ∧ mass c = r}

private theorem masses_nonempty (α : homology X s n) : (masses α).Nonempty := by
  obtain ⟨c,hc⟩ := represents_exists α
  exact ⟨mass c,c,hc,rfl⟩

private theorem masses_bddBelow (α : homology X s n) : BddBelow (masses α) := by
  refine ⟨0,?_⟩
  rintro _ ⟨c,_,rfl⟩
  exact mass_nonneg c

/-- The real ℓ¹-seminorm on actual relative singular homology. Infimizing over
all expressions allows repeated simplices to combine and cancel. -/
def relativeNorm (α : homology X s n) : ℝ := sInf (masses α)

theorem relativeNorm_nonneg (α : homology X s n) : 0 ≤ relativeNorm α :=
  le_csInf (masses_nonempty α) (by rintro _ ⟨c,_,rfl⟩; exact mass_nonneg c)

private theorem relativeNorm_le {c : expression X n} {α : homology X s n} (h : Represents c α) :
    relativeNorm α ≤ mass c := csInf_le (masses_bddBelow α) ⟨c,h,rfl⟩

/-- A continuous map of pairs does not increase the relative simplicial
seminorm of any class. Its action is the native induced relative homology map. -/
theorem relativeNorm_map_le (f : X ⟶ Y) (hf : Set.MapsTo f s t) (α : homology X s n) :
    relativeNorm (relativeHomologyMap coeff f hf n α) ≤ relativeNorm α := by
  apply le_csInf (masses_nonempty α)
  rintro _ ⟨c,hc,rfl⟩
  simpa only [mass_push] using relativeNorm_le (hc.push f hf)

@[simp] theorem relativeNorm_zero : relativeNorm (0 : homology X s n) = 0 := by
  apply le_antisymm _ (relativeNorm_nonneg _)
  have h : Represents ([] : expression X n) (0 : homology X s n) :=
    ⟨0,by simp [chain],((relative X s).homologyπ n).hom.map_zero⟩
  exact relativeNorm_le h

private theorem relativeNorm_smul_le (r : ℝ) (α : homology X s n) :
    relativeNorm (r • α) ≤ |r| * relativeNorm α := by
  by_cases hz : r = 0
  · simp [hz]
  have hr := abs_pos.mpr hz
  rw [mul_comm]
  apply (div_le_iff₀ hr).mp
  apply le_csInf (masses_nonempty α)
  rintro _ ⟨c,hc,rfl⟩
  apply (div_le_iff₀ hr).mpr
  simpa only [mass_scale,mul_comm] using relativeNorm_le (hc.scale r)

theorem relativeNorm_smul (r : ℝ) (α : homology X s n) :
    relativeNorm (r • α) = |r| * relativeNorm α := by
  refine le_antisymm (relativeNorm_smul_le r α) ?_
  by_cases hz : r = 0
  · simp [hz]
  have hi := relativeNorm_smul_le r⁻¹ (r • α)
  rw [smul_smul,inv_mul_cancel₀ hz,one_smul,abs_inv,← div_eq_inv_mul] at hi
  have back := (le_div_iff₀ (abs_pos.mpr hz)).mp hi
  simpa only [mul_comm] using back

theorem relativeNorm_add_le (α β : homology X s n) :
    relativeNorm (α+β) ≤ relativeNorm α + relativeNorm β := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (masses_nonempty α)
  rintro _ ⟨c,hc,rfl⟩
  apply sub_le_iff_le_add.mpr
  rw [add_comm (mass c)]
  apply sub_le_iff_le_add.mp
  apply le_csInf (masses_nonempty β)
  rintro _ ⟨d,hd,rfl⟩
  apply sub_le_iff_le_add.mpr
  simpa only [mass_append,add_comm (mass c)] using relativeNorm_le (hc.append hd)

/-- If the actual map on real relative singular homology sends the marked
class to d times the target class, the simplicial degree inequality follows. -/
theorem relative_degree_inequality (f : X ⟶ Y) (hf : Set.MapsTo f s t)
    (α : homology X s n) (β : homology Y t n) (d : ℝ)
    (degree : relativeHomologyMap coeff f hf n α = d • β) :
    |d| * relativeNorm β ≤ relativeNorm α := by
  rw [← relativeNorm_smul,← degree]
  exact relativeNorm_map_le f hf α

/-- A class expanded in absolute degree by a self-map has zero simplicial
seminorm. This applies also to compact oriented pairs with boundary. -/
theorem vanishes_of_self_map (f : X ⟶ X) (hf : Set.MapsTo f s s) (α : homology X s n)
    (d : ℝ) (expands : 1 < |d|) (degree : relativeHomologyMap coeff f hf n α = d • α) :
    relativeNorm α = 0 := by
  have bound := relative_degree_inequality f hf α α d degree
  have nn := relativeNorm_nonneg α
  by_contra nz
  nlinarith [mul_pos (sub_pos.mpr expands) (lt_of_le_of_ne nn (Ne.symm nz))]

/-- A signed degree on a single source boundary reads off the full relative degree.
The target carries its real top fundamental class and independent coordinates
on the oriented fundamental classes of its boundary components. All the
boundary maps and connecting homomorphisms here are those of singular homology. -/
theorem degree_from_one_boundary {ι : Type} [DecidableEq ι] (mark : ι) (f : X ⟶ Y)
    (hf : Set.MapsTo f s t) (a : homology X s (n+1)) (b : homology Y t (n+1))
    (spans : ∀ v : homology Y t (n+1), ∃ d : ℝ, v = d • b)
    (coord : ι → (((singularHomologyFunctor (ModuleCat ℝ) n).obj coeff).obj (TopCat.of t)) →ₗ[ℝ] ℝ)
    (target : ∀ i, coord i (relativeConnecting Y t coeff n b) = 1)
    (ε : ℝ) (unit : |ε| = 1)
    (boundary : ∀ i, coord i ((((singularHomologyFunctor (ModuleCat ℝ) n).obj coeff).map
        (relativeSubspaceMap f hf)) (relativeConnecting X s coeff n a)) =
        if i = mark then ε else 0) :
    relativeHomologyMap coeff f hf (n+1) a = ε • b ∧ (∀ i, i = mark) ∧
      relativeNorm b ≤ relativeNorm a := by
  obtain ⟨d,hd⟩ := spans (relativeHomologyMap coeff f hf (n+1) a)
  have natural := ConcreteCategory.congr_hom (relativeConnecting_naturality coeff f hf n) a
  have image (i : ι) := (congrArg (coord i) natural).symm.trans (boundary i)
  change ∀ i, coord i ((relativeConnecting Y t coeff n) ((relativeHomologyMap coeff f hf (n+1)) a)) =
      if i = mark then ε else 0 at image
  simp only [hd,map_smul,target,smul_eq_mul,mul_one] at image
  have de : d = ε := by simpa using image mark
  subst d
  refine ⟨hd,?_,?_⟩
  · intro i
    by_contra diff
    have zero : ε = 0 := by simpa [diff] using image i
    simp [zero] at unit
  · simpa only [unit,one_mul] using relative_degree_inequality f hf a b ε hd

#print axioms relativeNorm_map_le
#print axioms relativeNorm_smul
#print axioms relativeNorm_add_le
#print axioms relative_degree_inequality
#print axioms vanishes_of_self_map
#print axioms degree_from_one_boundary

section PointMass
private abbrev project (X : TopCat.{0}) (s : Set X) := relativeProjection X s coeff
private abbrev projectClass (X : TopCat.{0}) (s : Set X) (n : ℕ) := HomologicalComplex.homologyMap (project X s) n

private theorem represents_unique {c : expression X n} {a b : homology X s n}
    (ha : Represents c a) (hb : Represents c b) : a = b := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hb
  have eqzw := (ModuleCat.mono_iff_injective ((relative X s).iCycles n)).mp inferInstance (hz.symm.trans hw)
  rw [eqzw]

private theorem project_cycle {u : (absolute X).cycles n} {c : expression X n}
    (h : chain c = (absolute X).iCycles n u) :
    Represents c ((projectClass X s n) ((absolute X).homologyπ n u)) := by
  let p := project X s
  refine ⟨HomologicalComplex.cyclesMap p n u,?_,?_⟩
  · rw [h]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i p n) u).symm
  · exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality p n) u).symm

private def simplexCycle (σ : simplex X 0) : (absolute X).cycles 0 :=
  ((absolute X).liftCycles ((TopCat.toSSet.obj X).ιChainComplex (R := coeff) σ) 0 (by simp) (by simp; exact Limits.comp_zero)) (1:ℝ)

private theorem simplexCycle_chain (σ : simplex X 0) :
    (absolute X).iCycles 0 (simplexCycle σ) = fieldSimplexChain (k := ℝ) 0 σ :=
  ConcreteCategory.congr_hom ((absolute X).liftCycles_i ((TopCat.toSSet.obj X).ιChainComplex (R := coeff) σ)
    0 (by simp) (by simp; exact Limits.comp_zero)) (1:ℝ)

private theorem empty_projection_iso (X : TopCat.{0}) : IsIso (project X ∅) := by
  have h : relativeInclusion X ∅ coeff = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro σ
    let E : TopCat.{0} := TopCat.of ((∅ : Set X) : Type)
    exact isEmptyElim ((E.toSSetObjEquiv _ σ) (Convexity.StdSimplex.single 0))
  change IsIso (cokernel.π (relativeInclusion X ∅ coeff))
  rw [h]
  infer_instance

/-- The actual real class of one point in the ordinary homology of X,
written as the relative homology of the pair (X,∅). -/
def pointClass (x : X) : homology X ∅ 0 :=
  projectClass X ∅ 0 ((absolute X).homologyπ 0 (simplexCycle (TopCat.toSSetObj₀Equiv.symm x)))

private theorem represents_point (x : X) :
    Represents ([(1,TopCat.toSSetObj₀Equiv.symm x)] : expression X 0) (pointClass x) := by
  apply project_cycle
  simp [chain,simplexCycle_chain]

private noncomputable def augmentClass (X : TopCat.{0}) : homology X ∅ 0 ⟶ coeff := by
  let _ := empty_projection_iso X
  let e : (absolute X).homology 0 ≅ (relative X ∅).homology 0 := (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (project X ∅))
  exact e.inv ≫ (TopCat.toSSet.obj X).homology₀ε coeff

private theorem point_value (x : X) : augmentClass X (pointClass x) = 1 := by
  let _ := empty_projection_iso X
  let e : (absolute X).homology 0 ≅ (relative X ∅).homology 0 := (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (project X ∅))
  let σ := TopCat.toSSetObj₀Equiv.symm x
  let z := (absolute X).homologyπ 0 (simplexCycle σ)
  let aug : (absolute X).homology 0 ⟶ coeff := (TopCat.toSSet.obj X).homology₀ε coeff
  change aug (e.inv (e.hom z)) = 1
  have cancel : e.inv (e.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  refine (congrArg aug cancel).trans ?_
  exact ConcreteCategory.congr_hom (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε
    (TopCat.toSSet.obj X) coeff σ) (1:ℝ)

private def classSum : expression X 0 → homology X ∅ 0
  | List.nil => 0
  | List.cons (a,σ) rest => a • pointClass (TopCat.toSSetObj₀Equiv σ) + classSum rest

private theorem represents_classSum (c : expression X 0) : Represents c (classSum c) := by
  induction c with
  | nil => exact ⟨0,by simp [chain],((relative X ∅).homologyπ 0).hom.map_zero⟩
  | cons pair c h =>
    rcases pair with ⟨a,σ⟩
    have sing := (represents_point (TopCat.toSSetObj₀Equiv σ)).scale a
    simp only [Equiv.symm_apply_apply,scale,List.map_cons,List.map_nil,mul_one] at sing
    exact sing.append h

private theorem classSum_bound (c : expression X 0) : |augmentClass X (classSum c)| ≤ mass c := by
  induction c with
  | nil => simp [classSum,mass]
  | cons pair c ih =>
    rcases pair with ⟨a,σ⟩
    simp only [classSum,map_add,map_smul,smul_eq_mul,mass]
    have val := point_value (X := X) (TopCat.toSSetObj₀Equiv σ)
    rw [val,mul_one]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

/-- The seminorm is genuinely nonzero: on any space with a marked point
its homology class in degree zero has norm precisely one. -/
theorem relativeNorm_point (x : X) : relativeNorm (pointClass x) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [mass,abs_one,add_zero] using relativeNorm_le (represents_point x)
  · apply le_csInf (masses_nonempty (pointClass x))
    rintro _ ⟨c,hc,rfl⟩
    have eqc := represents_unique (represents_classSum c) hc
    have h := classSum_bound c
    rw [eqc,point_value (X := X) x,abs_one] at h
    exact h

end PointMass
#print axioms relativeNorm_point

end RicciFlow.Geometrization.SimplicialVolume
