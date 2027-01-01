/- The degree-two circle covering on an actual punctured-square product.
Ricci Flow Stacks Project contributors. The relative orientation class and its
two standard properties are explicit inputs to the three-dimensional corollary.
The nonzero boundary class and its actual doubled image are proved here.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/
import DifferentialGeometry.Topology.Homology.FieldPathCones
import DifferentialGeometry.Topology.Homology.Relative.Map
import DifferentialGeometry.Topology.Homology.Reduced
import DifferentialGeometry.Topology.Homology.FieldCycles
import DifferentialGeometry.Topology.Homology.Subdivision.AffineSimplex
import DifferentialGeometry.Topology.Covering.AddCircleLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/- The degree inequality for the real relative
simplicial seminorm. The representatives are actual finite singular chains in
the native relative homology of a pair. DifferentialGeometry at bafefb7c. -/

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

end RicciFlow.Geometrization.SimplicialVolume

end

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/- The cycle of an actual unit square in the torus, its doubled rectangle,
and the effect of doubling the circle fiber on real singular homology. -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology DifferentialGeometry.Homology
open Opposite Simplicial
open scoped Topology

namespace RicciFlow.Geometrization.TorusSquare

abbrev Angle := AddCircle (1 : ℝ)
abbrev Plane := ℝ × ℝ
abbrev Torus := Angle × Angle
abbrev K := fieldSingularChains (k := ℝ) (X := Torus)
abbrev coeff := ModuleCat.of ℝ ℝ

def project : C(Plane,Torus) :=
  ⟨fun p => (p.1,p.2),
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd)⟩

def doubleFiber : C(Torus,Torus) :=
  ⟨fun p => (p.1,p.2+p.2),continuous_fst.prodMk (continuous_snd.add continuous_snd)⟩

def linearDouble : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

def doubleChain : K ⟶ K :=
  ((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map (TopCat.ofHom doubleFiber)

def simplex {n : ℕ} (v : Fin (n+1) → Plane) : integralSingularSimplex n Torus :=
  (TopCat.toSSet.map (TopCat.ofHom project)).app (op ⦋n⦌) (affineSingularSimplex v)

def polygon {n : ℕ} (v : Fin (n+1) → Plane) : K.X n :=
  fieldSimplexChain n (simplex v)

private theorem face {n : ℕ} (v : Fin (n+2) → Plane) (i : Fin (n+2)) :
    (TopCat.toSSet.obj (TopCat.of Torus)).δ i (simplex v) = simplex (v ∘ i.succAbove) := by
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change project (affineSimplex v (Convexity.StdSimplex.map i.succAbove p)) =
    project (affineSimplex (v ∘ i.succAbove) p)
  exact congrArg project (DFunLike.congr_fun (affineSimplex_comp_map v i.succAbove) p)

private theorem translate {n : ℕ} (v : Fin (n+1) → Plane) (a : Plane)
    (vanishes : project a = 0) :
    polygon (fun i => v i + a) = polygon v := by
  apply congrArg (fieldSimplexChain n)
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change project (∑ i, p.weights i • (v i + a)) = project (∑ i, p.weights i • v i)
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,p.total_of_fintype,one_smul]
  change project _ + project a = _
  rw [vanishes,add_zero]

private theorem mapped {n : ℕ} (v : Fin (n+1) → Plane) :
    doubleChain.f n (polygon v) = polygon (linearDouble ∘ v) := by
  have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f
    (TopCat.toSSet.obj (TopCat.of Torus)) (TopCat.toSSet.obj (TopCat.of Torus))
    (TopCat.toSSet.map (TopCat.ofHom doubleFiber)) coeff (simplex v)) (1:ℝ)
  refine h.trans (congrArg (fieldSimplexChain n) ?_)
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change project (linearDouble (∑ i, p.weights i • v i)) =
    project (∑ i, p.weights i • linearDouble (v i))
  rw [map_sum]
  simp only [map_smul]

def segment (a b : Plane) := polygon ![a,b]
def triangle (a b c : Plane) := polygon ![a,b,c]
def tetrahedron (a b c d : Plane) := polygon ![a,b,c,d]

private theorem d_tri (a b c : Plane) :
    K.d 2 1 (triangle a b c) = segment b c - segment a c + segment a b := by
  rw [triangle,polygon,fieldSimplexChain_boundary_two]
  simp only [face]
  rfl

private theorem d_tet (a b c d : Plane) :
    K.d 3 2 (tetrahedron a b c d) =
      triangle b c d - triangle a c d + triangle a b d - triangle a b c := by
  rw [tetrahedron,polygon,fieldSimplexChain_boundary]
  simp only [face]
  change (∑ i : Fin 4, (-1:ℝ)^i.val • polygon (![a,b,c,d] ∘ i.succAbove)) = _
  rw [Fin.sum_univ_four]
  change (-(1:ℝ))^0 • triangle b c d + (-1:ℝ)^1 • triangle a c d +
    (-1:ℝ)^2 • triangle a b d + (-1:ℝ)^3 • triangle a b c = _
  norm_num
  abel

private abbrev o : Plane := (0,0)
private abbrev a : Plane := (1,0)
private abbrev b : Plane := (0,1)
private abbrev c : Plane := (1,1)
private abbrev d : Plane := (0,2)
private abbrev e : Plane := (1,2)

private theorem x_period : project a = 0 := Prod.ext (AddCircle.coe_period _) (by rfl)
private theorem y_period : project b = 0 := Prod.ext (by rfl) (AddCircle.coe_period _)

private theorem seg_move (v w h : Plane) (hh : project h = 0) :
    segment (v+h) (w+h) = segment v w := by
  have hfun : (![v+h,w+h] : Fin 2 → Plane) = fun i => ![v,w] i + h := by
    funext i; fin_cases i <;> rfl
  exact (congrArg polygon hfun).trans (translate _ _ hh)

private theorem tri_move (v w x h : Plane) (hh : project h = 0) :
    triangle (v+h) (w+h) (x+h) = triangle v w x := by
  have hfun : (![v+h,w+h,x+h] : Fin 3 → Plane) = fun i => ![v,w,x] i + h := by
    funext i; fin_cases i <;> rfl
  exact (congrArg polygon hfun).trans (translate _ _ hh)

/-- Two positively oriented halves of the quotient unit square. -/
def squareChain : K.X 2 := triangle o a c - triangle o b c

private theorem square_closed : K.d 2 1 squareChain = 0 := by
  have right : segment a c = segment o b := by
    convert seg_move o b a x_period using 2 <;> norm_num
  have top : segment b c = segment o a := by
    convert seg_move o a b y_period using 2 <;> norm_num
  simp only [squareChain,map_sub,d_tri,right,top]
  abel

/-- The chain whose faces match the two subdivisions of the double-height rectangle. -/
def rectangleFilling : K.X 3 :=
  tetrahedron o o a e - tetrahedron o o d e - tetrahedron o o a c +
  tetrahedron o o b c - tetrahedron o b c e + tetrahedron o b d e +
  tetrahedron o a c e - tetrahedron o o b d

private theorem double_polygon :
    doubleChain.f 2 squareChain = triangle o a e - triangle o d e := by
  simp only [squareChain,map_sub,triangle,mapped]
  congr 1 <;> apply congrArg polygon <;> funext i <;> fin_cases i <;>
    apply Prod.ext <;> norm_num [linearDouble]

theorem doubled_rectangle_boundary :
    K.d 3 2 rectangleFilling = doubleChain.f 2 squareChain - (2:ℝ) • squareChain := by
  have hi : triangle b c e = triangle o a c := by
    convert tri_move o a c b y_period using 2 <;> norm_num
  have hj : triangle b d e = triangle o b c := by
    convert tri_move o b c b y_period using 2 <;> norm_num
  have sides : triangle a c e = triangle o b d := by
    convert tri_move o b d a x_period using 2 <;> norm_num
  rw [double_polygon]
  simp only [rectangleFilling,map_add,map_sub,d_tet,squareChain,two_smul,
    hi,hj,sides]
  abel

private def squareCycle : K.cycles 2 :=
  (K.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv
    ((K.sc' 3 2 1).moduleCatCyclesIso.inv ⟨squareChain,square_closed⟩)

private theorem square_cycle_chain : K.iCycles 2 squareCycle = squareChain := by
  let z : fieldSingularCycles (k:=ℝ) (X:=Torus) 1 := ⟨squareChain,square_closed⟩
  have h₁ := ConcreteCategory.congr_hom (K.cyclesIsoSc'_inv_iCycles 3 2 1
    (by simp) (by simp)) ((K.sc' 3 2 1).moduleCatCyclesIso.inv z)
  have h₂ := ConcreteCategory.congr_hom ((K.sc' 3 2 1).moduleCatCyclesIso_inv_iCycles) z
  exact h₁.trans h₂

/-- The actual real singular homology class of the two triangles of the quotient square. -/
def squareClass : K.homology 2 := K.homologyπ 2 squareCycle

/-- The circle-doubling map takes the class of the quotient square to twice
itself in actual real singular homology. -/
theorem doubleFiber_square :
    HomologicalComplex.homologyMap doubleChain 2 squareClass = (2:ℝ) • squareClass := by
  have cyc : HomologicalComplex.cyclesMap doubleChain 2 squareCycle - (2:ℝ) • squareCycle =
      K.toCycles 3 2 rectangleFilling := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
    simp only [map_sub,map_smul,square_cycle_chain]
    have natural := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i doubleChain 2) squareCycle
    have fill := ConcreteCategory.congr_hom (K.toCycles_i 3 2) rectangleFilling
    exact (congrArg (fun v => v - (2:ℝ) • squareChain) (natural.trans
      (congrArg (doubleChain.f 2) square_cycle_chain))).trans
        (doubled_rectangle_boundary.symm.trans fill.symm)
  have zero := ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 3 2) rectangleFilling
  have equality := (congrArg (K.homologyπ 2) cyc).trans zero
  change K.homologyπ 2 (_ - _) = 0 at equality
  rw [map_sub,map_smul,sub_eq_zero] at equality
  have natural := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality doubleChain 2) squareCycle
  exact natural.trans equality

private abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))
private abbrev V {n : ℕ} (i : Fin (n+1)) : Δ n := Convexity.StdSimplex.single i

private theorem coordinate_lift {n : ℕ} (f : C(Δ n,Angle)) :
    ∃ g : C(Δ n,ℝ), ∀ x, (g x : Angle) = f x := by
  let s := Set.range (fun x : Δ n => (x.weights : Fin (n+1) → ℝ))
  have mem {u : Fin (n+1) → ℝ} : u ∈ s ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := by
    simp [s,Convexity.StdSimplex.range_toFun_comp_weights]
  have convex : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx₁,hx₂⟩ := mem.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem.mp hy
    apply mem.mpr
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx₁ i)) (mul_nonneg hb (hy₁ i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      hx₂,hy₂,mul_one,hab]
  let e : Δ n ≃ₜ s := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph
  let : LocallyPathConnectedSpace s := convex.locallyPathConnectedSpace
  let : ContractibleSpace s := convex.contractibleSpace ⟨_,⟨V (0:Fin (n+1)),rfl⟩⟩
  let : LocallyPathConnectedSpace (Δ n) := e.symm.isQuotientMap.locallyPathConnectedSpace
  let : ContractibleSpace (Δ n) := e.contractibleSpace
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (f (V 0))
  obtain ⟨g,⟨_,hg⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    f (V 0) v hv
  exact ⟨g,congrFun hg⟩

private def liftCoordinate {n : ℕ} (f : C(Δ n,Angle)) : C(Δ n,ℝ) := (coordinate_lift f).choose

private theorem increment {n : ℕ} (f : C(Δ n,Angle)) (g : C(Δ n,ℝ))
    (hg : ∀ x, (g x : Angle) = f x) (x y : Δ n) :
    liftCoordinate f y - liftCoordinate f x = g y - g x := by
  let a := liftCoordinate f
  have ha := (coordinate_lift f).choose_spec
  have diff (z : Δ n) : a z - g z ∈ AddSubgroup.zmultiples (1:ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact (ha z).trans (hg z).symm
  let d : Δ n → AddSubgroup.zmultiples (1:ℝ) := fun z => ⟨a z - g z,diff z⟩
  have cont : Continuous d := (a.continuous.sub g.continuous).subtype_mk _
  have same := congrArg Subtype.val
    (IsPreconnected.constant isPreconnected_univ cont.continuousOn (Set.mem_univ x) (Set.mem_univ y))
  change a x - g x = a y - g y at same
  change a y - a x = g y - g x
  linarith

private def firstCoord {n : ℕ} (σ : integralSingularSimplex n Torus) : C(Δ n,Angle) :=
  ContinuousMap.fst.comp ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌) σ)

private def secondCoord {n : ℕ} (σ : integralSingularSimplex n Torus) : C(Δ n,Angle) :=
  ContinuousMap.snd.comp ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌) σ)

private def simplexArea (σ : integralSingularSimplex 2 Torus) : ℝ :=
  (liftCoordinate (firstCoord σ) (V 1) - liftCoordinate (firstCoord σ) (V 0)) *
  (liftCoordinate (secondCoord σ) (V 2) - liftCoordinate (secondCoord σ) (V 1))

/-- Cup-product cochain built from the two lifted coordinate increments. -/
def areaCochain : K.X 2 →ₗ[ℝ] ℝ :=
  (fieldSingularChainBasis (k:=ℝ) (X:=Torus) 2).constr ℕ simplexArea

private theorem area_simplex (σ : integralSingularSimplex 2 Torus) :
    areaCochain (fieldSimplexChain 2 σ) = simplexArea σ := by
  rw [← fieldSingularChainBasis_apply]
  exact (fieldSingularChainBasis (k:=ℝ) (X:=Torus) 2).constr_basis ℕ _ σ

private theorem area_face (σ : integralSingularSimplex 3 Torus) (i : Fin 4) :
    simplexArea ((TopCat.toSSet.obj (TopCat.of Torus)).δ i σ) =
      (liftCoordinate (firstCoord σ) (V (i.succAbove 1)) -
        liftCoordinate (firstCoord σ) (V (i.succAbove 0))) *
      (liftCoordinate (secondCoord σ) (V (i.succAbove 2)) -
        liftCoordinate (secondCoord σ) (V (i.succAbove 1))) := by
  let faceMap : C(Δ 2,Δ 3) := ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩
  have fac (j : Fin 3) : faceMap (V j) = V (i.succAbove j) :=
    Convexity.StdSimplex.map_single j i.succAbove
  let τ := (TopCat.toSSet.obj (TopCat.of Torus)).δ i σ
  have hx := increment (firstCoord τ) ((liftCoordinate (firstCoord σ)).comp faceMap)
    (fun p => (coordinate_lift (firstCoord σ)).choose_spec (faceMap p)) (V 0) (V 1)
  have hy := increment (secondCoord τ) ((liftCoordinate (secondCoord σ)).comp faceMap)
    (fun p => (coordinate_lift (secondCoord σ)).choose_spec (faceMap p)) (V 1) (V 2)
  simp only [ContinuousMap.comp_apply,fac] at hx hy
  exact congrArg₂ (· * ·) hx hy

private theorem area_boundary : areaCochain.comp (K.d 3 2).hom = 0 := by
  apply (fieldSingularChainBasis (k:=ℝ) (X:=Torus) 3).ext
  intro σ
  rw [fieldSingularChainBasis_apply]
  change areaCochain (K.d 3 2 (fieldSimplexChain 3 σ)) = 0
  rw [fieldSimplexChain_boundary,map_sum]
  simp only [map_smul,area_simplex,area_face]
  let x : Fin 4 → ℝ := fun j => liftCoordinate (firstCoord σ) (V j)
  let y : Fin 4 → ℝ := fun j => liftCoordinate (secondCoord σ) (V j)
  change (∑ i : Fin 4, (-1:ℝ)^i.val •
    ((x (i.succAbove 1) - x (i.succAbove 0)) * (y (i.succAbove 2) - y (i.succAbove 1)))) = _
  rw [Fin.sum_univ_four]
  change (-1:ℝ)^0 * ((x 2 - x 1)*(y 3-y 2)) + (-1:ℝ)^1 * ((x 2-x 0)*(y 3-y 2)) +
    (-1:ℝ)^2 * ((x 1-x 0)*(y 3-y 1)) + (-1:ℝ)^3 * ((x 1-x 0)*(y 2-y 1)) = 0
  ring

private theorem area_triangle (u v w : Plane) :
    areaCochain (triangle u v w) = (v.1-u.1)*(w.2-v.2) := by
  rw [triangle,polygon,area_simplex]
  let vertices : Fin 3 → Plane := ![u,v,w]
  let σ := simplex vertices
  have hx := increment (firstCoord σ) (ContinuousMap.fst.comp (affineSimplex vertices))
    (fun _ => rfl) (V 0) (V 1)
  have hy := increment (secondCoord σ) (ContinuousMap.snd.comp (affineSimplex vertices))
    (fun _ => rfl) (V 1) (V 2)
  simp only [ContinuousMap.comp_apply,V,affineSimplex_vertex,ContinuousMap.fst_apply,
    ContinuousMap.snd_apply] at hx hy
  exact congrArg₂ (· * ·) hx hy

theorem square_area : areaCochain squareChain = 1 := by
  rw [squareChain,map_sub,area_triangle,area_triangle]
  norm_num

/-- The cup-product cochain detects the square but is unbounded on individual
singular triangles. This explains how a nonzero torus class can have zero
simplicial seminorm. -/
theorem unbounded_triangle_values (B : ℝ) :
    ∃ σ : integralSingularSimplex 2 Torus, B < areaCochain (fieldSimplexChain 2 σ) := by
  refine ⟨simplex ![o,a,(1,B+1)],?_⟩
  change B < areaCochain (triangle o a (1,B+1))
  rw [area_triangle]
  change B < (1-0)*(B+1-0)
  linarith

/-- A genuine two-dimensional cohomology evaluation reads one on the unit
square; in particular the marked singular homology class is nonzero. -/
theorem squareClass_detected :
    ∃ evaluation : K.homology 2 →ₗ[ℝ] ℝ, evaluation squareClass = 1 := by
  let f : K.cycles 2 ⟶ coeff := K.iCycles 2 ≫ ModuleCat.ofHom areaCochain
  have kills : K.toCycles 3 2 ≫ f = 0 := by
    apply ModuleCat.hom_ext
    ext v
    change areaCochain (K.iCycles 2 (K.toCycles 3 2 v)) = 0
    have h := ConcreteCategory.congr_hom (K.toCycles_i 3 2) v
    exact (congrArg areaCochain h).trans (LinearMap.congr_fun area_boundary v)
  obtain ⟨g,hg⟩ := CategoryTheory.Limits.CokernelCofork.IsColimit.desc'
    (K.homologyIsCokernel 3 2 (by simp)) f kills
  refine ⟨g.hom,?_⟩
  have h := ConcreteCategory.congr_hom hg squareCycle
  exact h.trans ((congrArg areaCochain square_cycle_chain).trans square_area)

theorem squareClass_ne_zero : squareClass ≠ 0 := by
  obtain ⟨v,hv⟩ := squareClass_detected
  intro hz
  rw [hz,map_zero] at hv
  exact zero_ne_one hv


end RicciFlow.Geometrization.TorusSquare

end

section
open Set Metric DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RicciFlow.Geometrization.MixedPrimeTorus
noncomputable section
abbrev Plane := ℝ × ℝ
def integerLattice : AddSubgroup Plane :=
  (AddSubgroup.zmultiples (1 : ℝ)).prod (AddSubgroup.zmultiples (1 : ℝ))


variable (Λ : AddSubgroup ℂ)
def puncturedSurface (r : ℝ) : Set (ℂ ⧸ Λ) :=
  (QuotientAddGroup.mk '' ball (0 : ℂ) r)ᶜ

private def planeProjection : C(ℂ, ℂ ⧸ Λ) := ⟨_, QuotientAddGroup.continuous_mk⟩

private abbrev LiftedSurface (r : ℝ) :=
  (QuotientAddGroup.mk (s := Λ)) ⁻¹' puncturedSurface Λ r

private theorem rim_norm (r : ℝ) (hr : 0 < r) (w : Circle) : ‖(r : ℂ) * w‖ = r := by
  simp [Complex.norm_real, Real.norm_of_nonneg hr.le]

private theorem rim_mem (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    ∀ w : Circle, (r : ℂ) * w ∈ LiftedSurface Λ r := by
  intro w
  rintro ⟨v, hv, hvw⟩
  have hw : (r : ℂ) * w ∈ closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right, rim_norm r hr]
  have hveq := hinj (ball_subset_closedBall hv) hw hvw
  rw [hveq, mem_ball, dist_zero_right, rim_norm r hr] at hv
  exact lt_irrefl r hv

private def liftedRim (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    C(Circle, LiftedSurface Λ r) :=
  ⟨fun w => ⟨(r : ℂ) * w, rim_mem Λ r hr hinj w⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

private def unitDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

private def restrictedProjection (r : ℝ) : C(LiftedSurface Λ r, puncturedSurface Λ r) :=
  ⟨(puncturedSurface Λ r).restrictPreimage (planeProjection Λ),
    (planeProjection Λ).continuous.restrictPreimage⟩

/-- The actual inclusion of the positively parameterized rim. -/
def punctureRim (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    C(Circle, puncturedSurface Λ r) := (restrictedProjection Λ r).comp (liftedRim Λ r hr hinj)

/-- The rim maps homeomorphically onto its image in the punctured surface. -/
theorem punctureRim_isClosedEmbedding [T2Space (ℂ ⧸ Λ)] (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    Topology.IsClosedEmbedding (punctureRim Λ r hr hinj) := by
  apply (punctureRim Λ r hr hinj).continuous.isClosedEmbedding
  intro v w h
  have hwin (z : Circle) : (r : ℂ) * z ∈ closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right, rim_norm r hr]
  have he := hinj (hwin v) (hwin w) (congrArg Subtype.val h)
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he)

/-- The image of the rim is the whole frontier of the removed disk. -/
theorem punctureRim_frontier [T2Space (ℂ ⧸ Λ)] (r : ℝ) (hr : 0 < r)
    (hinj : Set.InjOn (QuotientAddGroup.mk (s := Λ)) (closedBall 0 r)) :
    range (fun z => (punctureRim Λ r hr hinj z).val) = frontier (puncturedSurface Λ r) := by
  let q := QuotientAddGroup.mk (s := Λ)
  have hcl : closure (q '' ball 0 r) = q '' closedBall 0 r := by
    apply le_antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall)
        (((isCompact_closedBall (0 : ℂ) r).image QuotientAddGroup.continuous_mk).isClosed)
    · rw [← closure_ball (0 : ℂ) hr.ne']
      exact image_closure_subset_closure_image QuotientAddGroup.continuous_mk
  have hopen : IsOpen (q '' ball 0 r) := QuotientAddGroup.isOpenMap_coe _ isOpen_ball
  change _ = frontier (q '' ball 0 r)ᶜ
  rw [frontier_compl, frontier, hopen.interior_eq, hcl]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨(r : ℂ) * w, ?_, rfl⟩, (punctureRim Λ r hr hinj w).property⟩
    rw [mem_closedBall, dist_zero_right, rim_norm r hr]
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    have hn : ‖v‖ = r := by
      apply le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hv)
      exact le_of_not_gt fun hlt => h ⟨v, by simpa only [mem_ball, dist_zero_right] using hlt, rfl⟩
    have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
    use unitDirection v hv₀
    apply congrArg q
    change (r : ℂ) * (v / (‖v‖ : ℂ)) = v
    rw [hn, mul_div_assoc', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

def gaussianLattice : AddSubgroup ℂ :=
  integerLattice.comap Complex.equivRealProdAddHom.toAddMonoidHom

private abbrev WindingCircle := AddCircle (1 : ℝ)

private def gaussianCoordinates : ℂ →+ WindingCircle × WindingCircle :=
  ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).prodMap
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))).comp
    Complex.equivRealProdAddHom.toAddMonoidHom

private theorem gaussianCoordinates_ker : gaussianCoordinates.ker = gaussianLattice := by
  ext z
  change ((z.re : WindingCircle), (z.im : WindingCircle)) = 0 ↔
    z.re ∈ AddSubgroup.zmultiples (1 : ℝ) ∧ z.im ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [Prod.mk_eq_zero]
  exact and_congr (QuotientAddGroup.eq_zero_iff _) (QuotientAddGroup.eq_zero_iff _)

/-- Project real and imaginary coordinates modulo the integers. This identifies the
quotient by the square lattice with the topological product of two actual circles. -/
def gaussianTorusHomeomorph : (ℂ ⧸ gaussianLattice) ≃ₜ Circle × Circle := by
  let f := QuotientAddGroup.lift gaussianLattice gaussianCoordinates gaussianCoordinates_ker.ge
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro z hz
      induction z using QuotientAddGroup.induction_on with
      | _ z =>
        apply (QuotientAddGroup.eq_zero_iff z).mpr
        rw [← gaussianCoordinates_ker]
        exact hz
    · rintro ⟨x, y⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk (Complex.mk a b), rfl⟩
  let e := Equiv.ofBijective f hf
  refine (e.toHomeomorphOfContinuousOpen ?_ ?_).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero))
  · apply (QuotientAddGroup.isQuotientMap_mk gaussianLattice).continuous_iff.mpr
    exact (QuotientAddGroup.continuous_mk.prodMap QuotientAddGroup.continuous_mk).comp
      Complex.equivRealProdCLM.continuous
  · apply IsOpenMap.of_comp (QuotientAddGroup.continuous_mk (N := gaussianLattice))
      QuotientAddGroup.mk_surjective
    exact (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap

private theorem short_integer_eq_zero {x : ℝ} (hx : x ∈ AddSubgroup.zmultiples (1 : ℝ))
    (h : |x| < 1) : x = 0 := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hxm : (m : ℝ) = x := by simpa using hm
  rw [← hxm] at h ⊢
  have hlo : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp h).1
  have hhi : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h).2
  have hm₀ : m = 0 := by omega
  simp [hm₀]

/-- Two points of the closed quarter disk differ by a vector of norm at most one half.
No such nonzero vector can translate the square lattice to itself. -/
theorem quarterDisk_embedded :
    Set.InjOn (QuotientAddGroup.mk (s := gaussianLattice)) (closedBall 0 (1 / 4 : ℝ)) := by
  intro x hx y hy he
  have hsub := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hxy : ‖x - y‖ < 1 := by
    rw [mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  apply sub_eq_zero.mp
  apply Complex.ext
  · exact short_integer_eq_zero hsub.1 ((Complex.abs_re_le_norm _).trans_lt hxy)
  · exact short_integer_eq_zero hsub.2 ((Complex.abs_im_le_norm _).trans_lt hxy)

abbrev squareRim : C(Circle, puncturedSurface gaussianLattice (1 / 4 : ℝ)) :=
  punctureRim gaussianLattice (1 / 4) (by norm_num) quarterDisk_embedded

/-- The actual boundary in the square model, with its parameterization. -/
theorem squareRim_is_boundary :
    Topology.IsClosedEmbedding squareRim ∧
      range (fun z => (squareRim z).val) = frontier (puncturedSurface gaussianLattice (1 / 4)) := by
  have : T2Space (ℂ ⧸ gaussianLattice) := gaussianTorusHomeomorph.isEmbedding.t2Space
  exact ⟨punctureRim_isClosedEmbedding _ _ _ quarterDisk_embedded,
    punctureRim_frontier _ _ _ quarterDisk_embedded⟩


end
end RicciFlow.Geometrization.MixedPrimeTorus

end
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology
open RicciFlow.Geometrization.TorusSquare

namespace RicciFlow.Geometrization.ProductFiber

noncomputable section
variable {F : Type} [TopologicalSpace F]

/-- The genuine map on the Seifert product that squares just the circle. -/
def fiberSquare : C(F × Circle,F × Circle) :=
  ⟨fun p => (p.1,p.2^2),continuous_fst.prodMk (continuous_snd.pow 2)⟩

private abbrev turn := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)

/-- Parametrize the actual boundary by an angle on the rim and an angle on the fiber. -/
def rimTorus (r : C(Circle,F)) : C(Torus,F × Circle) :=
  (r.comp (⟨turn,turn.continuous⟩ : C(Angle,Circle))).prodMap (⟨turn,turn.continuous⟩ : C(Angle,Circle))

abbrev rimSet (r : C(Circle,F)) := Set.range (rimTorus r)

theorem square_preserves_rim (r : C(Circle,F)) :
    Set.MapsTo fiberSquare (rimSet r) (rimSet r) := by
  rintro p ⟨v,rfl⟩
  refine ⟨doubleFiber v,?_⟩
  apply Prod.ext
  · rfl
  change turn (v.2+v.2) = (turn v.2)^2
  simp only [turn,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,pow_two]

private def rimChart (r : C(Circle,F)) (h : Topology.IsEmbedding r) :
    Torus ≃ₜ rimSet r :=
  ((h.comp turn.isEmbedding).prodMap turn.isEmbedding).toHomeomorph

private abbrev H := (singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff

def rimClass (r : C(Circle,F)) (h : Topology.IsEmbedding r) : H.obj (TopCat.of (rimSet r)) :=
  ((H.mapIso (TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=TopCat.of (rimSet r)) (rimChart r h))).hom) squareClass

theorem rimClass_ne_zero (r : C(Circle,F)) (h : Topology.IsEmbedding r) :
    rimClass r h ≠ 0 := by
  intro z
  let e := H.mapIso (TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=TopCat.of (rimSet r)) (rimChart r h))
  have zero := e.toLinearEquiv.injective (z.trans e.toLinearEquiv.map_zero.symm)
  exact squareClass_ne_zero zero

/-- Squaring the fiber acts by two on the class of the actual parametrized
boundary in the product, including its topology as a subspace. -/
theorem square_on_rim (r : C(Circle,F)) (h : Topology.IsEmbedding r) :
    H.map (relativeSubspaceMap (TopCat.ofHom fiberSquare) (square_preserves_rim r))
      (rimClass r h) = (2:ℝ) • rimClass r h := by
  let e := (TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=TopCat.of (rimSet r)) (rimChart r h)).hom
  let g := relativeSubspaceMap (TopCat.ofHom fiberSquare) (square_preserves_rim r)
  have comm : e ≫ g = TopCat.ofHom doubleFiber ≫ e := by
    ext v : 1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change (turn v.2)^2 = turn (v.2+v.2)
    simp only [turn,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,pow_two]
  have natural : H.map e ≫ H.map g = H.map (TopCat.ofHom doubleFiber) ≫ H.map e := by
    rw [← Functor.map_comp,← Functor.map_comp,comm]
  have atSquare := ConcreteCategory.congr_hom natural squareClass
  change H.map g ((H.map e) squareClass) = (2:ℝ) • (H.map e) squareClass
  refine atSquare.trans ?_
  change H.map e (HomologicalComplex.homologyMap doubleChain 2 squareClass) = _
  rw [doubleFiber_square]
  exact (H.map e).hom.map_smul (2:ℝ) squareClass

/-- For a top relative class spanning its group and inducing either chosen
orientation on the rim torus, compute its actual degree and simplicial
seminorm. The sign and the class are arbitrary with the displayed properties. -/
theorem degree_and_norm (r : C(Circle,F)) (h : Topology.IsEmbedding r)
    (u : SimplicialVolume.homology (TopCat.of (F × Circle)) (rimSet r) 3)
    (generates : ∀ v : SimplicialVolume.homology (TopCat.of (F × Circle)) (rimSet r) 3, ∃ d : ℝ, v = d • u)
    (s : ℝ) (hs : s ≠ 0)
    (orientation : relativeConnecting (TopCat.of (F × Circle)) (rimSet r) coeff 2 u = s • rimClass r h) :
    relativeHomologyMap coeff (TopCat.ofHom fiberSquare) (square_preserves_rim r) 3 u =
        (2:ℝ) • u ∧ SimplicialVolume.relativeNorm u = 0 := by
  let f := TopCat.ofHom (fiberSquare (F:=F))
  let i := square_preserves_rim r
  let δ := relativeConnecting (TopCat.of (F × Circle)) (rimSet r) coeff 2
  obtain ⟨d,hd⟩ := generates (relativeHomologyMap coeff f i 3 u)
  have natural := ConcreteCategory.congr_hom (relativeConnecting_naturality coeff f i 2) u
  change H.map _ (δ u) = δ ((relativeHomologyMap coeff f i 3) u) at natural
  change δ u = _ at orientation
  rw [hd,map_smul,orientation,map_smul,square_on_rim,smul_smul,smul_smul] at natural
  have scalar : s*2 = d*s := smul_left_injective ℝ (rimClass_ne_zero r h) natural
  have de : d = 2 := by apply (mul_left_cancel₀ hs); linarith
  subst d
  exact ⟨hd,SimplicialVolume.vanishes_of_self_map f i u 2 (by norm_num) hd⟩

/-- Every absolute square class has its image in the pair with empty boundary. -/
def closedSquare : SimplicialVolume.homology (TopCat.of Torus) ∅ 2 :=
  HomologicalComplex.homologyMap (relativeProjection (TopCat.of Torus) ∅ coeff) 2 squareClass

/-- A nonzero class with zero simplicial norm on the actual torus. -/
theorem torus_norm_zero : closedSquare ≠ 0 ∧ SimplicialVolume.relativeNorm closedSquare = 0 := by
  let X := TopCat.of Torus
  let s : Set X := ∅
  let π := relativeProjection X s coeff
  let f := TopCat.ofHom doubleFiber
  have hf : Set.MapsTo f s s := fun _ h => h.elim
  have hzero : closedSquare ≠ 0 := by
    intro hz
    obtain ⟨a,ha⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp
      (relative_homology_exact_absolute X s coeff 2) squareClass hz
    have : IsEmpty s := ⟨fun t => t.property.elim⟩
    have empty := ModuleCat.subsingleton_of_isZero
      (isZero_singularHomology_of_isEmpty ℝ (X:=TopCat.of s) 2)
    have ae : a = 0 := empty.allEq a 0
    rw [ae,map_zero] at ha
    exact squareClass_ne_zero ha.symm
  have comm := congrArg (fun C => HomologicalComplex.homologyMap C 2)
    (relativeProjection_chainMap coeff f hf)
  rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at comm
  have point := ConcreteCategory.congr_hom comm squareClass
  have degree : relativeHomologyMap coeff f hf 2 closedSquare = (2:ℝ) • closedSquare := by
    refine point.trans ?_
    change HomologicalComplex.homologyMap π 2 (HomologicalComplex.homologyMap doubleChain 2 squareClass) = _
    rw [doubleFiber_square]
    exact (HomologicalComplex.homologyMap π 2).hom.map_smul (2:ℝ) squareClass
  exact ⟨hzero,SimplicialVolume.vanishes_of_self_map f hf closedSquare 2 (by norm_num) degree⟩

open MixedPrimeTorus

abbrev Fsquare := puncturedSurface gaussianLattice (1/4:ℝ)
abbrev productRim := rimSet squareRim
abbrev orientedRim := rimClass squareRim squareRim_is_boundary.1.isEmbedding

/-- With the standard orientation of the punctured square the circle around
the removed disk appears with the opposite sign in the boundary. -/
theorem punctured_product_degree_two
    (u : SimplicialVolume.homology (TopCat.of (Fsquare × Circle)) productRim 3)
    (generates : ∀ v : SimplicialVolume.homology (TopCat.of (Fsquare × Circle)) productRim 3, ∃ d : ℝ, v = d • u)
    (orientation : relativeConnecting (TopCat.of (Fsquare × Circle)) productRim coeff 2 u = -orientedRim) :
    relativeHomologyMap coeff (TopCat.ofHom fiberSquare) (square_preserves_rim squareRim) 3 u =
        (2:ℝ) • u ∧ SimplicialVolume.relativeNorm u = 0 := by
  exact degree_and_norm squareRim squareRim_is_boundary.1.isEmbedding u generates (-1) (by norm_num)
    (by simpa using orientation)

/-- The class tested by the relative orientation identity in this particular
punctured-square product is genuinely nonzero. -/
theorem quarter_rim_nonzero : orientedRim ≠ 0 :=
  rimClass_ne_zero squareRim squareRim_is_boundary.1.isEmbedding

end
end RicciFlow.Geometrization.ProductFiber

#print axioms RicciFlow.Geometrization.ProductFiber.torus_norm_zero
#print axioms RicciFlow.Geometrization.ProductFiber.rimClass_ne_zero
#print axioms RicciFlow.Geometrization.ProductFiber.square_on_rim
#print axioms RicciFlow.Geometrization.ProductFiber.degree_and_norm
#print axioms RicciFlow.Geometrization.ProductFiber.punctured_product_degree_two
#print axioms RicciFlow.Geometrization.ProductFiber.quarter_rim_nonzero
