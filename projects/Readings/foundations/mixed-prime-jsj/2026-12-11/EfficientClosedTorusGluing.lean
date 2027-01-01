/- A near-optimal nonzero closed chain with its actual signed Mayer–Vietoris image.
Ricci Flow Stacks Project contributors. The equivalence theorem and real degree-two uniform
boundary condition enter as quantified inputs. Lean 4.35.0-rc3 and paper revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/
import DifferentialGeometry.Topology.Homology.FieldPathCones
import DifferentialGeometry.Topology.Homology.Relative.Map
import DifferentialGeometry.Topology.Homology.Reduced
import DifferentialGeometry.Topology.Homology.FieldCycles
import DifferentialGeometry.Topology.Homology.Subdivision.AffineSimplex
import DifferentialGeometry.Topology.Covering.AddCircleLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.MayerVietoris
import DifferentialGeometry.Topology.Connected.CollaredCover

section
/- Controlling the product-side and seam coefficient sums in torus gluing. Real singular
chains, actual punctured-torus product, arbitrary torus homeomorphism, and the matching equation.
Ricci Flow Stacks Project contributors. Lean 4.35.0-rc3, DifferentialGeometry paper pin
bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

section
/- Real singular chains on the collared torus of a mixed prime.
Ricci Flow Stacks Project contributors. Includes the native Mayer–Vietoris calculation, both
boundary adjustments, the actual punctured product, and the arbitrary gluing winding determinant.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

section
/- The punctured-torus product with its actual relative three-cycle and fiber-doubling map.
Ricci Flow Stacks Project contributors. No orientation class, generating class or degree is assumed.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Triangle-times-interval and triangle-times-triangle shuffles are included below. -/

section
/- The degree-two circle covering on an actual punctured-square product.
Ricci Flow Stacks Project contributors. The relative orientation class and its
two standard properties are explicit inputs to the three-dimensional corollary.
The nonzero boundary class and its actual doubled image are proved here.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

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


/-- Push every simplex around a self-map and divide its coefficient by two at each step. -/
def halfCover (f : X ⟶ X) (c : expression X n) : ℕ → expression X n
  | 0 => c
  | j+1 => scale (1/2) (push f (halfCover f c j))

/-- The rescaled images of one starting representative all represent the same
class if the map doubles that class. Their displayed masses are exactly geometric. -/
theorem halfCover_representatives (f : X ⟶ X) (hf : Set.MapsTo f s s) (u : homology X s n)
    (degree : relativeHomologyMap coeff f hf n u = (2:ℝ) • u) :
    ∃ c : expression X n, ∀ j : ℕ, Represents (halfCover f c j) u ∧
      mass (halfCover f c j) = mass c / (2:ℝ)^j := by
  obtain ⟨c,hc⟩ := represents_exists u
  refine ⟨c,?_⟩
  intro j
  induction j with
  | zero => exact ⟨hc,by simp [halfCover]⟩
  | succ j ih =>
    constructor
    · have h := ((ih.1.push f hf).scale (1/2:ℝ))
      rw [degree,smul_smul] at h
      simpa [halfCover] using h
    · rw [halfCover,mass_scale,mass_push,ih.2,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),pow_succ]
      ring

/-- Choose a finite real coefficient list for a specified genuine singular chain. -/
theorem expression_of_chain (x : (absolute X).X n) : ∃ c : expression X n, chain c = x :=
  chain_surjective x

/-- One normalized push acts on the actual evaluated chain by one half times pushforward. -/
theorem halfCover_chain_succ (f : X ⟶ X) (c : expression X n) (j : ℕ) :
    chain (halfCover f c (j+1)) = (1/2:ℝ) •
      (((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map f).f n (chain (halfCover f c j)) := by
  change chain (scale (1/2) (push f (halfCover f c j))) = _
  exact (chain_scale _ _).trans (congrArg ((1/2:ℝ) • ·) (chain_push f _).symm)

/-- The sum of absolute coefficients of each displayed expression scales exactly. -/
theorem halfCover_mass (f : X ⟶ X) (c : expression X n) (j : ℕ) :
    mass (halfCover f c j) = mass c / (2:ℝ)^j := by
  induction j with
  | zero => simp [halfCover]
  | succ j ih =>
    rw [halfCover,mass_scale,mass_push,ih,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),pow_succ]
    ring

/-- Normalize the chosen chain representative, retaining its original relative class. -/
theorem halfCover_chosen (f : X ⟶ X) (hf : Set.MapsTo f s s) (u : homology X s n)
    (degree : relativeHomologyMap coeff f hf n u = (2:ℝ) • u)
    {c : expression X n} (hc : Represents c u) (j : ℕ) : Represents (halfCover f c j) u := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    have next := ((ih.push f hf).scale (1/2:ℝ))
    rw [degree,smul_smul] at next
    simpa [halfCover] using next

/-- Append the image of a finite list, with a specified scalar coefficient. -/
def addPushed (a : expression Y n) (f : X ⟶ Y) (b : expression X n) (r : ℝ) : expression Y n :=
  a ++ scale r (push f b)

theorem addPushed_chain (a : expression Y n) (f : X ⟶ Y) (b : expression X n) (r : ℝ) :
    chain (addPushed a f b r) = chain a + r •
      ((((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map f).f n (chain b)) := by
  exact (chain_append a _).trans (congrArg (chain a + ·) ((chain_scale _ _).trans
    (congrArg (r • ·) (chain_push _ _).symm)))

theorem addPushed_mass (a : expression Y n) (f : X ⟶ Y) (b : expression X n) (r : ℝ) :
    mass (addPushed a f b r) = mass a + |r| * mass b := by
  rw [addPushed,mass_append,mass_scale,mass_push]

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

/-- The simplicial seminorm of an absolute class, identified with the pair with empty boundary. -/
def closedNorm {X : TopCat.{0}} {n : ℕ} (u : (absolute X).homology n) : ℝ :=
  relativeNorm ((projectClass X ∅ n) u)

/-- Finite lists for the same absolute class with arbitrarily near-optimal coefficient sums
give an upper bound on its genuine simplicial seminorm. -/
theorem closedNorm_le_of_lists {X : TopCat.{0}} {n : ℕ} (u : (absolute X).homology n) (L : ℝ)
    (lists : ∀ η : ℝ, 0 < η → ∃ (c : expression X n) (z : (absolute X).cycles n),
      (absolute X).iCycles n z = chain c ∧ (absolute X).homologyπ n z = u ∧ mass c < L+η) :
    closedNorm u ≤ L := by
  by_contra! gt
  let η := (closedNorm u - L)/2
  have positive : 0 < η := by dsimp [η]; linarith
  obtain ⟨c,z,hc,hu,small⟩ := lists η positive
  have rep : Represents c ((projectClass X ∅ n) u) :=
    (congrArg ((projectClass X ∅ n)) hu) ▸ (project_cycle (s:=∅) hc.symm)
  have bound : closedNorm u ≤ mass c := relativeNorm_le rep
  dsimp [η] at small
  linarith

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


end

section
set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology DifferentialGeometry.Homology
open Opposite Simplicial
open scoped Topology
namespace RicciFlow.Geometrization.Perimeter

abbrev Plane := ℝ × ℝ
variable {X : Type} [TopologicalSpace X]
abbrev chains (X : Type) [TopologicalSpace X] := fieldSingularChains (k:=ℝ) (X:=X)

private def chartSimplex (C : C(Plane,X)) {n : ℕ} (v : Fin (n+1) → Plane) :
    integralSingularSimplex n X :=
  (TopCat.toSSet.map (TopCat.ofHom C)).app (op ⦋n⦌) (affineSingularSimplex v)

def chartChain (C : C(Plane,X)) {n : ℕ} (v : Fin (n+1) → Plane) : (chains X).X n :=
  fieldSimplexChain n (chartSimplex C v)

private theorem chart_face (C : C(Plane,X)) {n : ℕ} (v : Fin (n+2) → Plane) (i : Fin (n+2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (chartSimplex C v) =
      chartSimplex C (v ∘ i.succAbove) := by
  apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  exact congrArg C (DFunLike.congr_fun (affineSimplex_comp_map v i.succAbove) p)

private abbrev tri (C : C(Plane,X)) (a b c : Plane) := chartChain C ![a,b,c]
private abbrev tet (C : C(Plane,X)) (a b c d : Plane) := chartChain C ![a,b,c,d]

private theorem d_tet (C : C(Plane,X)) (a b c d : Plane) :
    (chains X).d 3 2 (tet C a b c d) =
      tri C b c d - tri C a c d + tri C a b d - tri C a b c := by
  rw [tet,chartChain,fieldSimplexChain_boundary]
  simp only [chart_face]
  change (∑ i : Fin 4, (-1:ℝ)^i.val • chartChain C (![a,b,c,d] ∘ i.succAbove)) = _
  rw [Fin.sum_univ_four]
  change (-1:ℝ)^0 • tri C b c d + (-1:ℝ)^1 • tri C a c d +
    (-1:ℝ)^2 • tri C a b d + (-1:ℝ)^3 • tri C a b c = _
  norm_num
  abel

/-- The two triangles traced by a unit-height rectangle, with its signed
horizontal interval. The ends may occur in either order. -/
def band (C : C(Plane,X)) (a b : ℝ) : (chains X).X 2 :=
  tri C (a,0) (b,0) (b,1) - tri C (a,0) (a,1) (b,1)

abbrev Boundaries (X : Type) [TopologicalSpace X] := LinearMap.range ((chains X).d 3 2).hom

/-- Reduce a two-chain modulo three-boundaries, even when its vertical ends are open. -/
def modulo (z : (chains X).X 2) : (chains X).X 2 ⧸ Boundaries X := Submodule.Quotient.mk z

private theorem shifted_chain (C : C(Plane,X)) {n : ℕ} (v : Fin (n+1) → Plane)
    (a : Plane) (ha : ∀ z, C (z+a) = C z) :
    chartChain C (fun i => v i + a) = chartChain C v := by
  apply congrArg (fieldSimplexChain n)
  apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change C (∑ i, p.weights i • (v i + a)) = C (∑ i, p.weights i • v i)
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,p.total_of_fintype,one_smul,ha]

private theorem tri_shift (C : C(Plane,X)) (x y z a : Plane) (ha : ∀ w, C (w+a) = C w) :
    tri C (x+a) (y+a) (z+a) = tri C x y z := by
  have h : (![x+a,y+a,z+a] : Fin 3 → Plane) = fun i => ![x,y,z] i + a := by
    funext i; fin_cases i <;> rfl
  exact (congrArg (chartChain C) h).trans (shifted_chain C _ a ha)

private def prism (C : C(Plane,X)) (a b c : ℝ) : (chains X).X 3 :=
  tet C 0 (a,0) (c,0) (c,1) - tet C 0 (a,0) (a,1) (c,1) -
  tet C 0 (a,0) (b,0) (b,1) + tet C 0 (a,0) (a,1) (b,1) -
  tet C 0 (b,0) (c,0) (c,1) + tet C 0 (b,0) (b,1) (c,1) +
  tet C 0 (a,0) (b,0) (c,0) - tet C 0 (a,1) (b,1) (c,1)

/-- A circle in the second coordinate closes the top and bottom. A vertical
cut now adds its left and right bands modulo actual singular boundaries. -/
theorem split_band (C : C(Plane,X)) (period : ∀ z, C (z+(0,1)) = C z)
    (a b c : ℝ) : modulo (band C a c) = modulo (band C a b) + modulo (band C b c) := by
  have top : tri C (a,1) (b,1) (c,1) = tri C (a,0) (b,0) (c,0) := by
    simpa using tri_shift C (a,0) (b,0) (c,0) (0,1) period
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk (band C a b + band C b c)
  apply (Submodule.Quotient.eq (Boundaries X)).mpr
  refine ⟨prism C a b c,?_⟩
  simp only [prism,map_sub,map_add,d_tet,top,band]
  abel

theorem reverse_band (C : C(Plane,X)) (period : ∀ z, C (z+(0,1)) = C z)
    (a b : ℝ) : modulo (band C b a) = -modulo (band C a b) := by
  have zero := split_band C period a a a
  have aa : modulo (band C a a) = 0 := by
    apply add_left_cancel (a:=modulo (band C a a))
    simpa using zero.symm
  have ac := split_band C period a b a
  rw [aa] at ac
  exact eq_neg_of_add_eq_zero_right ac.symm

/-- Unit-horizontal translation of both ends when the first coordinate is periodic. -/
theorem band_period (C : C(Plane,X)) (period : ∀ z, C (z+(1,0)) = C z)
    (a b : ℝ) : band C (a+1) (b+1) = band C a b := by
  apply congrArg₂ (· - ·)
  · simpa using tri_shift C (a,0) (b,0) (b,1) (1,0) period
  · simpa using tri_shift C (a,0) (a,1) (b,1) (1,0) period

private theorem segment_value {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin (n+1)))
    (q : Fin (n+1) → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, p.weights i * q i) ∈ Set.Icc (0:ℝ) 1 := by
  have := (convex_Icc (0:ℝ) 1).sum_mem (fun i _ => p.weights_nonneg i) p.total_of_fintype
    (fun i _ => hq i)
  exact this

private theorem parameter_chart {n : ℕ} (C D : C(Plane,X)) (a b c d : ℝ)
    (v : Fin (n+1) → Plane) (hu : ∀ i, (v i).1 ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t : ℝ,
      C (a+(b-a)*u,t) = D (c+(d-c)*u,t)) :
    chartChain C (fun i => (a+(b-a)*(v i).1,(v i).2)) =
      chartChain D (fun i => (c+(d-c)*(v i).1,(v i).2)) := by
  apply congrArg (fieldSimplexChain n)
  apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  let u := ∑ i, p.weights i * (v i).1
  let t := ∑ i, p.weights i * (v i).2
  have coord (a b : ℝ) :
      (∑ i, p.weights i • (a+(b-a)*(v i).1,(v i).2)) = (a+(b-a)*u,t) := by
    apply Prod.ext
    · change (LinearMap.fst ℝ ℝ ℝ) (∑ i, p.weights i • (a+(b-a)*(v i).1,(v i).2)) = _
      rw [map_sum]
      simp only [map_smul,LinearMap.fst_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        ← Finset.sum_mul,p.total_of_fintype,one_mul]
      change a + ∑ i, p.weights i * ((b-a)*(v i).1) = a + (b-a)*u
      unfold u
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · change (LinearMap.snd ℝ ℝ ℝ) (∑ i, p.weights i • (a+(b-a)*(v i).1,(v i).2)) = _
      rw [map_sum];rfl
  change C (∑ i, p.weights i • (a+(b-a)*(v i).1,(v i).2)) =
    D (∑ i, p.weights i • (c+(d-c)*(v i).1,(v i).2))
  rw [coord,coord]
  exact h u (segment_value p (fun i => (v i).1) hu) t

/-- Equal parametrized strips define equal genuine two-chains. -/
theorem band_congr (C D : C(Plane,X)) (a b c d : ℝ)
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t : ℝ,
      C (a+(b-a)*u,t) = D (c+(d-c)*u,t)) : band C a b = band D c d := by
  have h0 := parameter_chart C D a b c d (![ (0,0),(1,0),(1,1)] : Fin 3 → Plane)
    (by intro i; fin_cases i <;> norm_num) h
  have h1 := parameter_chart C D a b c d (![ (0,0),(0,1),(1,1)] : Fin 3 → Plane)
    (by intro i; fin_cases i <;> norm_num) h
  have first (a b : ℝ) :
      (fun i => (a+(b-a)*(![(0,0),(1,0),(1,1)] i : Plane).1,
        (![(0,0),(1,0),(1,1)] i : Plane).2)) = ![(a,0),(b,0),(b,1)] := by
    funext i;fin_cases i <;> simp
  have second (a b : ℝ) :
      (fun i => (a+(b-a)*(![(0,0),(0,1),(1,1)] i : Plane).1,
        (![(0,0),(0,1),(1,1)] i : Plane).2)) = ![(a,0),(a,1),(b,1)] := by
    funext i;fin_cases i <;> simp
  simp only [first,second] at h0 h1
  exact congrArg₂ (· - ·) h0 h1

/-- Boundary of the radial annulus when the angular coordinate is periodic. -/
theorem d_band (C : C(Plane,X)) (a b : ℝ) (period : ∀ z, C (z+(0,1)) = C z) :
    (chains X).d 2 1 (band C a b) =
      chartChain C ![(b,0),(b,1)] - chartChain C ![(a,0),(a,1)] := by
  have dt (x y z : Plane) : (chains X).d 2 1 (tri C x y z) =
      chartChain C ![y,z] - chartChain C ![x,z] + chartChain C ![x,y] := by
    rw [tri,chartChain,fieldSimplexChain_boundary_two];simp only [chart_face];rfl
  have moved := shifted_chain C (![(a,0),(b,0)] : Fin 2 → Plane) (0,1) period
  have h : (fun i => (![(a,0),(b,0)] i : Plane)+(0,1)) = ![(a,1),(b,1)] := by
    funext i;fin_cases i <;> simp
  rw [h] at moved
  simp only [band,map_sub,dt,moved]
  abel

/-- Reading four strips around a square perimeter, identifications of
oppositely parametrized straight sides cancel the whole swept torus. -/
theorem perimeter_null (C : C(Plane,X))
    (pv : ∀ z, C (z+(0,1)) = C z) (ph : ∀ z, C (z+(1,0)) = C z)
    (eastWest : ∀ s ∈ Set.Icc (-1/8:ℝ) (1/8), ∀ t : ℝ, C (1/2-s,t) = C (s,t))
    (northSouth : ∀ s ∈ Set.Icc (1/8:ℝ) (3/8), ∀ t : ℝ, C (1-s,t) = C (s,t)) :
    modulo (band C 0 1) = 0 := by
  have shift : band C (7/8) 1 = band C (-1/8) 0 := by
    convert band_period C ph (-1/8) 0 using 1
    norm_num
  have west : band C (3/8) (5/8) = band C (1/8) (-1/8) := by
    apply band_congr
    intro u hu t
    rw [show (3/8:ℝ)+(5/8-3/8)*u = 1/2-(1/8-u/4) by ring,
      show (1/8:ℝ)+(-1/8-1/8)*u = 1/8-u/4 by ring]
    exact eastWest _ ⟨by linarith [hu.2],by linarith [hu.1]⟩ t
  have south : band C (5/8) (7/8) = band C (3/8) (1/8) := by
    apply band_congr
    intro u hu t
    rw [show (5/8:ℝ)+(7/8-5/8)*u = 1-(3/8-u/4) by ring,
      show (3/8:ℝ)+(1/8-3/8)*u = 3/8-u/4 by ring]
    exact northSouth _ ⟨by linarith [hu.2],by linarith [hu.1]⟩ t
  rw [split_band C pv 0 (7/8) 1,shift,add_comm,← split_band C pv (-1/8) 0 (7/8),
    split_band C pv (-1/8) (1/8) (7/8),split_band C pv (1/8) (3/8) (7/8),
    split_band C pv (3/8) (5/8) (7/8),west,south,
    reverse_band C pv (-1/8) (1/8),reverse_band C pv (1/8) (3/8)]
  abel

end RicciFlow.Geometrization.Perimeter

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology Metric Set
open RicciFlow.Geometrization
open MixedPrimeTorus TorusSquare ProductFiber
open Opposite Simplicial
open scoped Topology unitInterval

namespace RicciFlow.Geometrization.RadialProduct

abbrev P := Fsquare × Circle
private abbrev turn := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)

private def width (w : Circle) : ℝ := max |(w:ℂ).re| |(w:ℂ).im|

private theorem width_pos (w : Circle) : 0 < width w := by
  by_contra! h
  obtain ⟨hx,hy⟩ := max_le_iff.mp h
  have z : (w:ℂ) = 0 := Complex.ext (abs_nonpos_iff.mp hx) (abs_nonpos_iff.mp hy)
  exact Circle.coe_ne_zero w z

private theorem width_le_one (w : Circle) : width w ≤ 1 := by
  apply max_le
  · simpa using Complex.abs_re_le_norm (w:ℂ)
  · simpa using Complex.abs_im_le_norm (w:ℂ)

private def outerRadius (w : Circle) : ℝ := (1/2) / width w

private theorem outerRadius_ge (w : Circle) : 1/4 ≤ outerRadius w := by
  apply (le_div_iff₀ (width_pos w)).mpr
  linarith [width_le_one w]

private def radius (t : unitInterval) (w : Circle) : ℝ :=
  (1-(t:ℝ))*(1/4) + (t:ℝ)*outerRadius w

private theorem radius_range (t : unitInterval) (w : Circle) :
    1/4 ≤ radius t w ∧ radius t w ≤ outerRadius w := by
  constructor
  · have := mul_nonneg t.property.1 (sub_nonneg.mpr (outerRadius_ge w))
    unfold radius
    linarith
  · have := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (outerRadius_ge w))
    unfold radius
    linarith

private def radialPoint (t : unitInterval) (w : Circle) : ℂ :=
  (radius t w : ℂ) * w

private theorem radial_bounds (t : unitInterval) (w : Circle) :
    1/4 ≤ ‖radialPoint t w‖ ∧ |(radialPoint t w).re| ≤ 1/2 ∧
      |(radialPoint t w).im| ≤ 1/2 := by
  have hr := radius_range t w
  have nn : 0 ≤ radius t w := le_trans (by norm_num) hr.1
  have span : radius t w * width w ≤ 1/2 := (le_div_iff₀ (width_pos w)).mp hr.2
  refine ⟨?_,?_,?_⟩
  · simpa [radialPoint,norm_mul,Complex.norm_real,Real.norm_of_nonneg nn] using hr.1
  · simp only [radialPoint,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      abs_mul,abs_of_nonneg nn]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) nn).trans span
  · simp only [radialPoint,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      abs_mul,abs_of_nonneg nn]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) nn).trans span

private theorem short_integer {x : ℝ} (h : x ∈ AddSubgroup.zmultiples (1:ℝ))
    (small : |x| < 1) : x = 0 := by
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm' : (m:ℝ) = x := by simpa using hm
  rw [← hm'] at small ⊢
  have hi : m < 1 := by exact_mod_cast (abs_lt.mp small).2
  have lo : (-1:ℤ) < m := by exact_mod_cast (abs_lt.mp small).1
  have zero : m = 0 := by omega
  simp [zero]

/-- Points in the fundamental square outside the central open quarter disk
also avoid every lattice translate of that disk. -/
private theorem square_safe (z : ℂ) (hn : 1/4 ≤ ‖z‖)
    (hx : |z.re| ≤ 1/2) (hy : |z.im| ≤ 1/2) :
    QuotientAddGroup.mk (s:=gaussianLattice) z ∈ Fsquare := by
  rintro ⟨v,hv,eq⟩
  rw [mem_ball,dist_zero_right] at hv
  have member := QuotientAddGroup.eq_iff_sub_mem.mp eq
  have small (a b : ℝ) (ha : |a| ≤ ‖v‖) (hb : |b| ≤ 1/2) : |a-b| < 1 := by
    linarith [abs_sub a b]
  have re : v.re-z.re = 0 := short_integer member.1 (small _ _ (Complex.abs_re_le_norm v) hx)
  have im : v.im-z.im = 0 := short_integer member.2 (small _ _ (Complex.abs_im_le_norm v) hy)
  have same := Complex.ext (sub_eq_zero.mp re) (sub_eq_zero.mp im)
  exact (not_lt.mpr hn) (same ▸ hv)

private def sweepPoint (t : unitInterval) (w : Circle) : Fsquare :=
  ⟨QuotientAddGroup.mk (radialPoint t w), square_safe _ (radial_bounds t w).1
    (radial_bounds t w).2.1 (radial_bounds t w).2.2⟩

private theorem continuous_sweep : Continuous (fun p : unitInterval × Circle => sweepPoint p.1 p.2) := by
  apply Continuous.subtype_mk
  apply QuotientAddGroup.continuous_mk.comp
  have cw : Continuous width := ((Complex.continuous_re.comp continuous_subtype_val).abs).max
    ((Complex.continuous_im.comp continuous_subtype_val).abs)
  have cR : Continuous outerRadius := continuous_const.div cw (fun w => (width_pos w).ne')
  have cr : Continuous (fun p : unitInterval × Circle => radius p.1 p.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul (cR.comp continuous_snd))
  exact (Complex.continuous_ofReal.comp cr).mul (continuous_subtype_val.comp continuous_snd)

private def outer : C(Torus,P) :=
  ⟨fun p => (sweepPoint 1 (turn p.1),turn p.2),
    (continuous_sweep.comp (continuous_const.prodMk (turn.continuous.comp continuous_fst))).prodMk
      (turn.continuous.comp continuous_snd)⟩

private def rim_to_perimeter :
    ContinuousMap.Homotopy (rimTorus squareRim) outer where
  toFun p := (sweepPoint p.1 (turn p.2.1),turn p.2.2)
  continuous_toFun := (continuous_sweep.comp (continuous_fst.prodMk
    (turn.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
      (turn.continuous.comp (continuous_snd.comp continuous_snd))
  map_zero_left p := by
    apply Prod.ext
    · apply Subtype.ext
      change QuotientAddGroup.mk ((radius 0 (turn p.1) : ℂ) * (turn p.1)) = _
      change QuotientAddGroup.mk ((radius 0 (turn p.1) : ℂ) * (turn p.1)) =
        QuotientAddGroup.mk (((1/4:ℝ):ℂ) * (turn p.1))
      rw [show radius 0 (turn p.1) = 1/4 by simp [radius]]
    · rfl
  map_one_left _ := rfl

private def traced : C(Perimeter.Plane,P) := outer.comp project

private def circleAt (s : ℝ) : Circle := turn (s:Angle)

private theorem coordinate_re (s : ℝ) : (circleAt s : ℂ).re = Real.cos (2*Real.pi*s) := by
  simp only [circleAt,turn,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    div_one,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]

private theorem coordinate_im (s : ℝ) : (circleAt s : ℂ).im = Real.sin (2*Real.pi*s) := by
  simp only [circleAt,turn,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    div_one,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

private theorem east_width (s : ℝ) (hs : s ∈ Icc (-1/8:ℝ) (1/8)) :
    width (circleAt s) = (circleAt s:ℂ).re := by
  have upper := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ 2*Real.pi)
  have lower := mul_le_mul_of_nonneg_left hs.1 (by positivity : 0 ≤ 2*Real.pi)
  let θ := 2*Real.pi*s
  have theta : -(Real.pi/4) ≤ θ ∧ θ ≤ Real.pi/4 := by
    dsimp [θ];constructor <;> linarith
  have cospos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,theta.1],by linarith [Real.pi_pos,theta.2]⟩
  have twice : 0 ≤ Real.cos (2*θ) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [theta.1],by linarith [theta.2]⟩
  rw [Real.cos_two_mul] at twice
  have lt : |Real.sin θ| ≤ Real.cos θ := abs_le_of_sq_le_sq
    (by nlinarith [Real.sin_sq_add_cos_sq θ]) cospos
  simp only [width,coordinate_re,coordinate_im]
  change max |Real.cos θ| |Real.sin θ| = Real.cos θ
  rw [abs_of_nonneg cospos,max_eq_left lt]

private theorem north_width (s : ℝ) (hs : s ∈ Icc (1/8:ℝ) (3/8)) :
    width (circleAt s) = (circleAt s:ℂ).im := by
  have upper := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ 2*Real.pi)
  have lower := mul_le_mul_of_nonneg_left hs.1 (by positivity : 0 ≤ 2*Real.pi)
  let θ := 2*Real.pi*s
  have theta : Real.pi/4 ≤ θ ∧ θ ≤ 3*Real.pi/4 := by
    dsimp [θ];constructor <;> linarith
  have sinpos : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [theta.1,Real.pi_pos]) (by linarith [theta.2,Real.pi_pos])
  have twice : Real.cos (2*θ) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
    (by linarith [theta.1]) (by linarith [theta.2])
  rw [Real.cos_two_mul] at twice
  have lt : |Real.cos θ| ≤ Real.sin θ := abs_le_of_sq_le_sq
    (by nlinarith [Real.sin_sq_add_cos_sq θ]) sinpos
  simp only [width,coordinate_re,coordinate_im]
  change max |Real.cos θ| |Real.sin θ| = Real.sin θ
  rw [abs_of_nonneg sinpos,max_eq_right lt]

private theorem one_re (w : Circle) : (radialPoint 1 w).re = (1/2) / width w * (w:ℂ).re := by
  simp [radialPoint,radius,outerRadius]

private theorem one_im (w : Circle) : (radialPoint 1 w).im = (1/2) / width w * (w:ℂ).im := by
  simp [radialPoint,radius,outerRadius]

private theorem edge_x (s : ℝ) (hs : s ∈ Icc (-1/8:ℝ) (1/8)) :
    radialPoint 1 (circleAt (1/2-s)) - radialPoint 1 (circleAt s) = -1 := by
  have ar : (circleAt (1/2-s):ℂ).re = -(circleAt s:ℂ).re := by
    rw [coordinate_re,coordinate_re,show 2*Real.pi*(1/2-s)=Real.pi-2*Real.pi*s by ring,
      Real.cos_pi_sub]
  have ai : (circleAt (1/2-s):ℂ).im = (circleAt s:ℂ).im := by
    rw [coordinate_im,coordinate_im,show 2*Real.pi*(1/2-s)=Real.pi-2*Real.pi*s by ring,
      Real.sin_pi_sub]
  have sym : width (circleAt (1/2-s)) = width (circleAt s) := by simp only [width,ar,ai,abs_neg]
  have pos : 0 < (circleAt s:ℂ).re := (east_width s hs) ▸ width_pos _
  apply Complex.ext
  · rw [Complex.sub_re,one_re,one_re,sym,ar,east_width s hs]
    simp only [Complex.neg_re,Complex.one_re]
    field_simp
    ring
  · rw [Complex.sub_im,one_im,one_im,sym,ai,sub_self]
    simp

private theorem edge_y (s : ℝ) (hs : s ∈ Icc (1/8:ℝ) (3/8)) :
    radialPoint 1 (circleAt (1-s)) - radialPoint 1 (circleAt s) = -Complex.I := by
  have ar : (circleAt (1-s):ℂ).re = (circleAt s:ℂ).re := by
    rw [coordinate_re,coordinate_re,show 2*Real.pi*(1-s)=2*Real.pi-2*Real.pi*s by ring,
      Real.cos_two_pi_sub]
  have ai : (circleAt (1-s):ℂ).im = -(circleAt s:ℂ).im := by
    rw [coordinate_im,coordinate_im,show 2*Real.pi*(1-s)=2*Real.pi-2*Real.pi*s by ring,
      Real.sin_two_pi_sub]
  have sym : width (circleAt (1-s)) = width (circleAt s) := by simp only [width,ar,ai,abs_neg]
  have pos : 0 < (circleAt s:ℂ).im := (north_width s hs) ▸ width_pos _
  apply Complex.ext
  · rw [Complex.sub_re,one_re,one_re,sym,ar,sub_self]
    simp
  · rw [Complex.sub_im,one_im,one_im,sym,ai,north_width s hs]
    simp only [Complex.neg_im,Complex.I_im]
    field_simp
    ring

theorem swept_perimeter_bounds : Perimeter.modulo (Perimeter.band traced 0 1) = 0 := by
  apply Perimeter.perimeter_null
  · intro z
    apply congrArg outer
    apply Prod.ext
    · change (((z.1+0:ℝ):Angle)) = _
      rw [add_zero]
      rfl
    · exact AddCircle.coe_add_period 1 z.2
  · intro z
    apply congrArg outer
    apply Prod.ext
    · exact AddCircle.coe_add_period 1 z.1
    · change (((z.2+0:ℝ):Angle)) = _
      rw [add_zero]
      rfl
  · intro s hs t
    apply Prod.ext
    · apply Subtype.ext
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change radialPoint 1 (circleAt (1/2-s)) - radialPoint 1 (circleAt s) ∈ gaussianLattice
      rw [edge_x s hs]
      change (-1:ℂ).re ∈ AddSubgroup.zmultiples (1:ℝ) ∧
        (-1:ℂ).im ∈ AddSubgroup.zmultiples (1:ℝ)
      simp
    · rfl
  · intro s hs t
    apply Prod.ext
    · apply Subtype.ext
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change radialPoint 1 (circleAt (1-s)) - radialPoint 1 (circleAt s) ∈ gaussianLattice
      rw [edge_y s hs]
      change (-Complex.I).re ∈ AddSubgroup.zmultiples (1:ℝ) ∧
        (-Complex.I).im ∈ AddSubgroup.zmultiples (1:ℝ)
      simp
    · rfl

private abbrev H₂ := (singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff
private abbrev CS := (singularChainComplexFunctor (ModuleCat ℝ)).obj coeff

theorem square_representative : ∃ z : K.cycles 2, K.iCycles 2 z = squareChain ∧
    K.homologyπ 2 z = squareClass := by
  refine ⟨_,?_,rfl⟩
  let z := (K.cyclesIsoSc' 3 2 1 (by simp) (by simp))
  have h₁ := ConcreteCategory.congr_hom (K.cyclesIsoSc'_inv_iCycles 3 2 1 (by simp) (by simp))
  have h₂ := ConcreteCategory.congr_hom ((K.sc' 3 2 1).moduleCatCyclesIso_inv_iCycles)
  exact (h₁ _).trans (h₂ _)

private theorem actual_outer_image : (CS.map (TopCat.ofHom outer)).f 2 squareChain =
    Perimeter.band traced 0 1 := by
  have h {n : ℕ} (v : Fin (n+1) → TorusSquare.Plane) :
      (CS.map (TopCat.ofHom outer)).f n (polygon v) = Perimeter.chartChain traced v := by
    have hp := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f
      (TopCat.toSSet.obj (TopCat.of Torus)) (TopCat.toSSet.obj (TopCat.of P))
      (TopCat.toSSet.map (TopCat.ofHom outer)) coeff (simplex v)) (1:ℝ)
    exact hp
  simp only [squareChain,map_sub,triangle,h]
  rfl

private theorem outer_null : H₂.map (TopCat.ofHom outer) squareClass = 0 := by
  have range : Perimeter.band traced 0 1 ∈ Perimeter.Boundaries P :=
    (Submodule.Quotient.mk_eq_zero (Perimeter.Boundaries P)).mp swept_perimeter_bounds
  obtain ⟨b,hb⟩ := range
  obtain ⟨z,hz,rep⟩ := square_representative
  let L := Perimeter.chains P
  let m := CS.map (TopCat.ofHom outer)
  have match_cycles : HomologicalComplex.cyclesMap m 2 z = L.toCycles 3 2 b := by
    apply (ModuleCat.mono_iff_injective (L.iCycles 2)).mp inferInstance
    have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 2) z
    have hd := ConcreteCategory.congr_hom (L.toCycles_i 3 2) b
    exact hi.trans (((congrArg (m.f 2) hz).trans actual_outer_image).trans (hb.symm.trans hd.symm))
  have nat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 2) z
  rw [← rep]
  refine nat.trans ?_
  change L.homologyπ 2 (HomologicalComplex.cyclesMap m 2 z) = _
  rw [match_cycles]
  exact ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ 3 2) b

/-- The actual inclusion kills the oriented rim torus in the absolute
two-dimensional singular homology of the punctured-square product. -/
theorem actual_rim_bounds :
    HomologicalComplex.homologyMap (relativeInclusion (TopCat.of P) productRim coeff) 2
      orientedRim = 0 := by
  let h := ((squareRim_is_boundary.1.isEmbedding.comp turn.isEmbedding).prodMap
    turn.isEmbedding).toHomeomorph
  let e := (TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=TopCat.of productRim) h).hom
  let inc := TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(productRim,P))
  have he : e ≫ inc = TopCat.ofHom (rimTorus squareRim) := by ext v : 1; rfl
  have eq := ConcreteCategory.congr_hom (H₂.map_comp e inc).symm squareClass
  rw [he] at eq
  have homot : TopCat.Homotopy (TopCat.ofHom (rimTorus squareRim)) (TopCat.ofHom outer) :=
    rim_to_perimeter
  have hom := homot.congr_homologyMap_singularChainComplexFunctor coeff 2
  exact eq.trans ((ConcreteCategory.congr_hom hom squareClass).trans outer_null)

/-- An actual nonzero relative three-dimensional singular homology class
with the specified boundary. There is no input orientation class or degree. -/
theorem relative_class_exists :
    ∃ a : SimplicialVolume.homology (TopCat.of P) productRim 3,
      relativeConnecting (TopCat.of P) productRim coeff 2 a = -orientedRim ∧ a ≠ 0 := by
  have bound : HomologicalComplex.homologyMap (relativeInclusion (TopCat.of P) productRim coeff)
      2 (-orientedRim) = 0 := by
    exact ((HomologicalComplex.homologyMap (relativeInclusion (TopCat.of P) productRim coeff)
      2).hom.map_neg orientedRim).trans (by rw [actual_rim_bounds,neg_zero])
  obtain ⟨a,ha⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp
    (relative_homology_exact_subspace (TopCat.of P) productRim coeff 2) (-orientedRim) bound
  refine ⟨a,ha,?_⟩
  intro hz
  rw [hz,map_zero] at ha
  exact quarter_rim_nonzero (neg_eq_zero.mp ha.symm)

private abbrev SF := Perimeter.chains Fsquare
private def paramLoop {X : Type} [TopologicalSpace X] (f : C(ℝ,X)) (a b : ℝ) :
    DifferentialGeometry.Topology.integralSingularSimplex 1 X :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋1⦌) (affineSingularSimplex ![a,b])

/-- One positively traversed circle as a singular simplex, with either integer lift at its ends. -/
def circleLoop : DifferentialGeometry.Topology.integralSingularSimplex 1 Circle :=
  paramLoop ⟨circleAt,turn.continuous.comp (AddCircle.continuous_mk' (1:ℝ))⟩ 0 1

/-- The actual boundary loop in the punctured square. -/
def rimLoop : DifferentialGeometry.Topology.integralSingularSimplex 1 Fsquare :=
  (TopCat.toSSet.map (TopCat.ofHom squareRim)).app _ circleLoop

private def outerBase : C(ℝ,Fsquare) :=
  ⟨fun t => sweepPoint 1 (circleAt t),continuous_sweep.comp
    (continuous_const.prodMk (turn.continuous.comp (AddCircle.continuous_mk' (1:ℝ))))⟩

private def rimBase : C(ℝ,Fsquare) :=
  squareRim.comp ⟨circleAt,turn.continuous.comp (AddCircle.continuous_mk' (1:ℝ))⟩

private abbrev line {X : Type} [TopologicalSpace X] (f : C(ℝ,X)) (a b : ℝ) :=
  DifferentialGeometry.Topology.fieldSimplexChain (k:=ℝ) 1 (paramLoop f a b)

private def edgeClass (a b : ℝ) : SF.X 1 ⧸ LinearMap.range (SF.d 2 1).hom :=
  Submodule.Quotient.mk (line outerBase a b)

private theorem edge_add (a b c : ℝ) :
    edgeClass a c = edgeClass a b + edgeClass b c := by
  let triSimplex := (TopCat.toSSet.map (TopCat.ofHom outerBase)).app (Opposite.op ⦋2⦌)
    (affineSingularSimplex ![a,b,c])
  have d : SF.d 2 1 (DifferentialGeometry.Topology.fieldSimplexChain 2 triSimplex) =
      line outerBase b c - line outerBase a c + line outerBase a b := by
    rw [DifferentialGeometry.Topology.fieldSimplexChain_boundary_two]
    have face (i : Fin 3) : (TopCat.toSSet.obj (TopCat.of Fsquare)).δ i triSimplex =
        (TopCat.toSSet.map (TopCat.ofHom outerBase)).app (Opposite.op ⦋1⦌)
          (affineSingularSimplex (![a,b,c] ∘ i.succAbove)) := by
      apply ((TopCat.of Fsquare).toSSetObjEquiv (Opposite.op ⦋1⦌)).injective
      ext t : 1
      exact congrArg outerBase (DFunLike.congr_fun
        (affineSimplex_comp_map ![a,b,c] i.succAbove) t)
    simp only [face]
    rfl
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk (line outerBase a b + line outerBase b c)
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-(DifferentialGeometry.Topology.fieldSimplexChain 2 triSimplex),?_⟩
  rw [map_neg,d]
  abel

private theorem edge_reverse (a b : ℝ) : edgeClass b a = -edgeClass a b := by
  have aa : edgeClass a a = 0 := by
    apply add_left_cancel (a:=edgeClass a a)
    simpa using (edge_add a a a).symm
  have h := edge_add a b a
  rw [aa] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem exchange (a b c d : ℝ) (h : ∀ u ∈ Icc (0:ℝ) 1,
    outerBase (a+(b-a)*u) = outerBase (c+(d-c)*u)) : edgeClass a b = edgeClass c d := by
  apply congrArg (fun s => Submodule.Quotient.mk (DifferentialGeometry.Topology.fieldSimplexChain
    (k:=ℝ) 1 s))
  apply ((TopCat.of Fsquare).toSSetObjEquiv (Opposite.op ⦋1⦌)).injective
  ext p : 1
  have aff (a b : ℝ) : affineSimplex ![a,b] p = a+(b-a)*p.weights 1 := by
    change (∑ i : Fin 2, p.weights i • (![a,b] : Fin 2 → ℝ) i) = _
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul]
    rw [show p.weights 0 = 1 - p.weights 1 by linarith [p.total_fin_two]]
    ring
  change outerBase (affineSimplex ![a,b] p) = outerBase (affineSimplex ![c,d] p)
  rw [aff,aff]
  apply h _ ⟨p.weights_nonneg _,?_⟩
  linarith [p.weights_nonneg 0,p.total_fin_two]

private theorem outer_loop_bounds :
    ∃ b : SF.X 2, SF.d 2 1 b = line outerBase 0 1 := by
  have shift : edgeClass (7/8) 1 = edgeClass (-1/8) 0 := by
    apply exchange
    intro u _
    change sweepPoint 1 (circleAt _) = sweepPoint 1 (circleAt _)
    apply congrArg (sweepPoint 1)
    apply congrArg turn
    rw [show (7/8:ℝ)+(1-7/8)*u = ((-1/8)+(0-(-1/8))*u)+1 by ring]
    exact AddCircle.coe_add_period _ _
  have west : edgeClass (3/8) (5/8) = edgeClass (1/8) (-1/8) := by
    apply exchange
    intro u hu
    let s := 1/8-u/4
    have hs : s ∈ Icc (-1/8:ℝ) (1/8) := ⟨by dsimp [s];linarith [hu.2],by dsimp [s];linarith [hu.1]⟩
    rw [show (3/8:ℝ)+(5/8-3/8)*u = 1/2-s by dsimp [s];ring,
      show (1/8:ℝ)+(-1/8-1/8)*u = s by dsimp [s];ring]
    apply Subtype.ext
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change radialPoint 1 (circleAt (1/2-s)) - radialPoint 1 (circleAt s) ∈ gaussianLattice
    rw [edge_x s hs]
    change (-1:ℂ).re ∈ AddSubgroup.zmultiples (1:ℝ) ∧ (-1:ℂ).im ∈ AddSubgroup.zmultiples (1:ℝ)
    simp
  have south : edgeClass (5/8) (7/8) = edgeClass (3/8) (1/8) := by
    apply exchange
    intro u hu
    let s := 3/8-u/4
    have hs : s ∈ Icc (1/8:ℝ) (3/8) := ⟨by dsimp [s];linarith [hu.2],by dsimp [s];linarith [hu.1]⟩
    rw [show (5/8:ℝ)+(7/8-5/8)*u = 1-s by dsimp [s];ring,
      show (3/8:ℝ)+(1/8-3/8)*u = s by dsimp [s];ring]
    apply Subtype.ext
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change radialPoint 1 (circleAt (1-s)) - radialPoint 1 (circleAt s) ∈ gaussianLattice
    rw [edge_y s hs]
    change (-Complex.I).re ∈ AddSubgroup.zmultiples (1:ℝ) ∧
      (-Complex.I).im ∈ AddSubgroup.zmultiples (1:ℝ)
    simp
  have null : edgeClass 0 1 = 0 := by
    rw [edge_add 0 (7/8) 1,shift,add_comm,← edge_add (-1/8) 0 (7/8),
      edge_add (-1/8) (1/8) (7/8),edge_add (1/8) (3/8) (7/8),
      edge_add (3/8) (5/8) (7/8),west,south,edge_reverse (-1/8) (1/8),edge_reverse (1/8) (3/8)]
    abel
  exact (Submodule.Quotient.mk_eq_zero _).mp null

private def annulus : C(Perimeter.Plane,Fsquare) :=
  ⟨fun p => sweepPoint (Set.projIcc 0 1 zero_le_one p.1) (circleAt p.2),continuous_sweep.comp
    (((continuous_projIcc (h := (zero_le_one : (0:ℝ)≤1))).comp continuous_fst).prodMk
      (turn.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd)))⟩

/-- A genuine real singular two-chain in the punctured surface whose boundary
is the clockwise quarter-rim, with its given parametrization. -/
theorem clockwise_surface_filling :
    ∃ w : SF.X 2, SF.d 2 1 w = -DifferentialGeometry.Topology.fieldSimplexChain 1 rimLoop := by
  let C := annulus
  have per (z : Perimeter.Plane) : C (z+(0,1)) = C z := by
    change sweepPoint (Set.projIcc 0 1 zero_le_one (z.1+0)) (turn ((z.2+1:ℝ):Angle)) = _
    rw [add_zero,AddCircle.coe_add_period]
    rfl
  have d := Perimeter.d_band C 0 1 per
  have side (r : ℝ) (f : C(ℝ,Fsquare)) (h : ∀ t, C (r,t) = f t) :
      Perimeter.chartChain C ![(r,0),(r,1)] = line f 0 1 := by
    apply congrArg (DifferentialGeometry.Topology.fieldSimplexChain 1)
    apply ((TopCat.of Fsquare).toSSetObjEquiv (Opposite.op ⦋1⦌)).injective
    ext p : 1
    change C (affineSimplex ![(r,0),(r,1)] p) = f (affineSimplex ![0,1] p)
    have ar : affineSimplex ![(r,(0:ℝ)),(r,1)] p = (r,affineSimplex ![(0:ℝ),1] p) := by
      change (∑ i : Fin 2, p.weights i • (![(r,(0:ℝ)),(r,1)] : Fin 2 → Perimeter.Plane) i) =
        (r,∑ i : Fin 2, p.weights i • (![(0:ℝ),1] : Fin 2 → ℝ) i)
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      apply Prod.ext
      · change p.weights 0*r+p.weights 1*r=r
        rw [← add_mul,p.total_fin_two,one_mul]
      · rfl
    rw [ar,h]
  have htop : ∀ t, C (1,t) = outerBase t := by
    intro t
    change sweepPoint (Set.projIcc 0 1 zero_le_one 1) _ = _
    rw [Set.projIcc_right];rfl
  have hbottom : ∀ t, C (0,t) = rimBase t := by
    intro t
    apply Subtype.ext
    change QuotientAddGroup.mk ((radius (Set.projIcc 0 1 zero_le_one 0) (circleAt t) : ℂ) * _) =
      QuotientAddGroup.mk (((1/4:ℝ):ℂ) * _)
    rw [Set.projIcc_left]
    change QuotientAddGroup.mk ((radius 0 (circleAt t) : ℂ) * ((circleAt t):ℂ)) =
      QuotientAddGroup.mk (((1/4:ℝ):ℂ) * ((circleAt t):ℂ))
    rw [show radius 0 (circleAt t) = 1/4 by simp [radius]]
  rw [side _ _ htop,side _ _ hbottom] at d
  obtain ⟨b,hb⟩ := outer_loop_bounds
  refine ⟨Perimeter.band C 0 1-b,?_⟩
  rw [map_sub,d,hb]
  change line outerBase 0 1 - line rimBase 0 1 - line outerBase 0 1 = -line rimBase 0 1
  abel

end RicciFlow.Geometrization.RadialProduct

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology DifferentialGeometry.Homology
open Opposite Simplicial
open scoped Topology

namespace RicciFlow.Geometrization.SingularShuffle
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev chains (X : Type) [TopologicalSpace X] := fieldSingularChains (k:=ℝ) (X:=X)
abbrev sx (X : Type) [TopologicalSpace X] (n : ℕ) := integralSingularSimplex n X

private def tile {n m k : ℕ} (σ : sx X n) (τ : sx Y m)
    (v : Fin (k+1) → Fin (n+1) × Fin (m+1)) : sx (X×Y) k :=
  ((TopCat.of (X×Y)).toSSetObjEquiv (op ⦋k⦌)).symm
    ((((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ).comp
      ⟨Convexity.StdSimplex.map (fun j => (v j).1),Convexity.StdSimplex.continuous_map ℝ _⟩).prodMk
     (((TopCat.of Y).toSSetObjEquiv (op ⦋m⦌) τ).comp
      ⟨Convexity.StdSimplex.map (fun j => (v j).2),Convexity.StdSimplex.continuous_map ℝ _⟩))

private def cell {n m k : ℕ} (σ : sx X n) (τ : sx Y m)
    (v : Fin (k+1) → Fin (n+1) × Fin (m+1)) : (chains (X×Y)).X k :=
  fieldSimplexChain k (tile σ τ v)

abbrev face {X : Type} [TopologicalSpace X] {n : ℕ} (σ : sx X (n+1)) (i : Fin (n+2)) :=
  (TopCat.toSSet.obj (TopCat.of X)).δ i σ

private theorem tile_face {n m k : ℕ} (σ : sx X n) (τ : sx Y m)
    (v : Fin (k+2) → Fin (n+1) × Fin (m+1)) (i : Fin (k+2)) :
    face (tile σ τ v) i = tile σ τ (v ∘ i.succAbove) := by
  apply ((TopCat.of (X×Y)).toSSetObjEquiv (op ⦋k⦌)).injective
  ext p : 1
  apply Prod.ext
  · apply congrArg (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ))
    exact Convexity.StdSimplex.map_map _ _ _
  · apply congrArg (((TopCat.of Y).toSSetObjEquiv (op ⦋m⦌) τ))
    exact Convexity.StdSimplex.map_map _ _ _

private theorem left_face {n m k : ℕ} (σ : sx X (n+1)) (τ : sx Y m) (i : Fin (n+2))
    (v : Fin (k+1) → Fin (n+1) × Fin (m+1)) :
    cell (face σ i) τ v = cell σ τ (fun j => (i.succAbove (v j).1,(v j).2)) := by
  apply congrArg (fieldSimplexChain _)
  apply ((TopCat.of (X×Y)).toSSetObjEquiv (op ⦋k⦌)).injective
  ext p : 1
  apply Prod.ext
  · apply congrArg (((TopCat.of X).toSSetObjEquiv (op ⦋n+1⦌) σ))
    exact Convexity.StdSimplex.map_map _ _ _
  · rfl

private theorem right_face {n m k : ℕ} (σ : sx X n) (τ : sx Y (m+1)) (i : Fin (m+2))
    (v : Fin (k+1) → Fin (n+1) × Fin (m+1)) :
    cell σ (face τ i) v = cell σ τ (fun j => ((v j).1,i.succAbove (v j).2)) := by
  apply congrArg (fieldSimplexChain _)
  apply ((TopCat.of (X×Y)).toSSetObjEquiv (op ⦋k⦌)).injective
  ext p : 1
  apply Prod.ext
  · rfl
  · apply congrArg (((TopCat.of Y).toSSetObjEquiv (op ⦋m+1⦌) τ))
    exact Convexity.StdSimplex.map_map _ _ _
private theorem above2_0_0 : (0:Fin 2).succAbove (0:Fin 1) = 1 := rfl

private theorem above2_1_0 : (1:Fin 2).succAbove (0:Fin 1) = 0 := rfl

private theorem above3_0_0 : (0:Fin 3).succAbove (0:Fin 2) = 1 := rfl

private theorem above3_0_1 : (0:Fin 3).succAbove (1:Fin 2) = 2 := rfl

private theorem above3_1_0 : (1:Fin 3).succAbove (0:Fin 2) = 0 := rfl

private theorem above3_1_1 : (1:Fin 3).succAbove (1:Fin 2) = 2 := rfl

private theorem above3_2_0 : (2:Fin 3).succAbove (0:Fin 2) = 0 := rfl

private theorem above3_2_1 : (2:Fin 3).succAbove (1:Fin 2) = 1 := rfl

private theorem leftVertices2 {n m : ℕ} (i : Fin (n+2)) (v0 v1 : Fin (n+1) × Fin (m+1)) :
    (fun j => (i.succAbove (![v0,v1] j).1,(![v0,v1] j).2)) = ![(i.succAbove (v0).1,(v0).2),(i.succAbove (v1).1,(v1).2)] := by
  funext j
  fin_cases j <;> rfl

private theorem rightVertices2 {n m : ℕ} (i : Fin (m+2)) (v0 v1 : Fin (n+1) × Fin (m+1)) :
    (fun j => ((![v0,v1] j).1,i.succAbove (![v0,v1] j).2)) = ![((v0).1,i.succAbove (v0).2),((v1).1,i.succAbove (v1).2)] := by
  funext j
  fin_cases j <;> rfl

private theorem skip3_0 {A : Type} (v0 v1 v2 : A) :
    ![v0,v1,v2] ∘ (0:Fin 3).succAbove = ![v1,v2] := by
  funext j
  fin_cases j <;> rfl

private theorem skip3_1 {A : Type} (v0 v1 v2 : A) :
    ![v0,v1,v2] ∘ (1:Fin 3).succAbove = ![v0,v2] := by
  funext j
  fin_cases j <;> rfl

private theorem skip3_2 {A : Type} (v0 v1 v2 : A) :
    ![v0,v1,v2] ∘ (2:Fin 3).succAbove = ![v0,v1] := by
  funext j
  fin_cases j <;> rfl

private theorem leftVertices3 {n m : ℕ} (i : Fin (n+2)) (v0 v1 v2 : Fin (n+1) × Fin (m+1)) :
    (fun j => (i.succAbove (![v0,v1,v2] j).1,(![v0,v1,v2] j).2)) = ![(i.succAbove (v0).1,(v0).2),(i.succAbove (v1).1,(v1).2),(i.succAbove (v2).1,(v2).2)] := by
  funext j
  fin_cases j <;> rfl

private theorem rightVertices3 {n m : ℕ} (i : Fin (m+2)) (v0 v1 v2 : Fin (n+1) × Fin (m+1)) :
    (fun j => ((![v0,v1,v2] j).1,i.succAbove (![v0,v1,v2] j).2)) = ![((v0).1,i.succAbove (v0).2),((v1).1,i.succAbove (v1).2),((v2).1,i.succAbove (v2).2)] := by
  funext j
  fin_cases j <;> rfl

private theorem skip4_0 {A : Type} (v0 v1 v2 v3 : A) :
    ![v0,v1,v2,v3] ∘ (0:Fin 4).succAbove = ![v1,v2,v3] := by
  funext j
  fin_cases j <;> rfl

private theorem skip4_1 {A : Type} (v0 v1 v2 v3 : A) :
    ![v0,v1,v2,v3] ∘ (1:Fin 4).succAbove = ![v0,v2,v3] := by
  funext j
  fin_cases j <;> rfl

private theorem skip4_2 {A : Type} (v0 v1 v2 v3 : A) :
    ![v0,v1,v2,v3] ∘ (2:Fin 4).succAbove = ![v0,v1,v3] := by
  funext j
  fin_cases j <;> rfl

private theorem skip4_3 {A : Type} (v0 v1 v2 v3 : A) :
    ![v0,v1,v2,v3] ∘ (3:Fin 4).succAbove = ![v0,v1,v2] := by
  funext j
  fin_cases j <;> rfl

private theorem leftVertices4 {n m : ℕ} (i : Fin (n+2)) (v0 v1 v2 v3 : Fin (n+1) × Fin (m+1)) :
    (fun j => (i.succAbove (![v0,v1,v2,v3] j).1,(![v0,v1,v2,v3] j).2)) = ![(i.succAbove (v0).1,(v0).2),(i.succAbove (v1).1,(v1).2),(i.succAbove (v2).1,(v2).2),(i.succAbove (v3).1,(v3).2)] := by
  funext j
  fin_cases j <;> rfl

private theorem rightVertices4 {n m : ℕ} (i : Fin (m+2)) (v0 v1 v2 v3 : Fin (n+1) × Fin (m+1)) :
    (fun j => ((![v0,v1,v2,v3] j).1,i.succAbove (![v0,v1,v2,v3] j).2)) = ![((v0).1,i.succAbove (v0).2),((v1).1,i.succAbove (v1).2),((v2).1,i.succAbove (v2).2),((v3).1,i.succAbove (v3).2)] := by
  funext j
  fin_cases j <;> rfl

private theorem skip5_0 {A : Type} (v0 v1 v2 v3 v4 : A) :
    ![v0,v1,v2,v3,v4] ∘ (0:Fin 5).succAbove = ![v1,v2,v3,v4] := by
  funext j
  fin_cases j <;> rfl

private theorem skip5_1 {A : Type} (v0 v1 v2 v3 v4 : A) :
    ![v0,v1,v2,v3,v4] ∘ (1:Fin 5).succAbove = ![v0,v2,v3,v4] := by
  funext j
  fin_cases j <;> rfl

private theorem skip5_2 {A : Type} (v0 v1 v2 v3 v4 : A) :
    ![v0,v1,v2,v3,v4] ∘ (2:Fin 5).succAbove = ![v0,v1,v3,v4] := by
  funext j
  fin_cases j <;> rfl

private theorem skip5_3 {A : Type} (v0 v1 v2 v3 v4 : A) :
    ![v0,v1,v2,v3,v4] ∘ (3:Fin 5).succAbove = ![v0,v1,v2,v4] := by
  funext j
  fin_cases j <;> rfl

private theorem skip5_4 {A : Type} (v0 v1 v2 v3 v4 : A) :
    ![v0,v1,v2,v3,v4] ∘ (4:Fin 5).succAbove = ![v0,v1,v2,v3] := by
  funext j
  fin_cases j <;> rfl


private def piece10 (σ : sx X 1) (τ : sx Y 0) : (chains (X×Y)).X 1 :=
  cell σ τ ![(0,0),(1,0)]


private def piece01 (σ : sx X 0) (τ : sx Y 1) : (chains (X×Y)).X 1 :=
  cell σ τ ![(0,0),(0,1)]


private def piece20 (σ : sx X 2) (τ : sx Y 0) : (chains (X×Y)).X 2 :=
  cell σ τ ![(0,0),(1,0),(2,0)]


private def piece02 (σ : sx X 0) (τ : sx Y 2) : (chains (X×Y)).X 2 :=
  cell σ τ ![(0,0),(0,1),(0,2)]


private def piece11 (σ : sx X 1) (τ : sx Y 1) : (chains (X×Y)).X 2 :=
  cell σ τ ![(0,0),(1,0),(1,1)] -
    cell σ τ ![(0,0),(0,1),(1,1)]


private def piece21 (σ : sx X 2) (τ : sx Y 1) : (chains (X×Y)).X 3 :=
  cell σ τ ![(0,0),(1,0),(2,0),(2,1)] -
    cell σ τ ![(0,0),(1,0),(1,1),(2,1)] +
    cell σ τ ![(0,0),(0,1),(1,1),(2,1)]


private def piece12 (σ : sx X 1) (τ : sx Y 2) : (chains (X×Y)).X 3 :=
  cell σ τ ![(0,0),(1,0),(1,1),(1,2)] -
    cell σ τ ![(0,0),(0,1),(1,1),(1,2)] +
    cell σ τ ![(0,0),(0,1),(0,2),(1,2)]


private def piece22 (σ : sx X 2) (τ : sx Y 2) : (chains (X×Y)).X 4 :=
  cell σ τ ![(0,0),(1,0),(2,0),(2,1),(2,2)] -
    cell σ τ ![(0,0),(1,0),(1,1),(2,1),(2,2)] +
    cell σ τ ![(0,0),(1,0),(1,1),(1,2),(2,2)] +
    cell σ τ ![(0,0),(0,1),(1,1),(2,1),(2,2)] -
    cell σ τ ![(0,0),(0,1),(1,1),(1,2),(2,2)] +
    cell σ τ ![(0,0),(0,1),(0,2),(1,2),(2,2)]


private theorem d_cell2 {n m : ℕ} (σ : sx X n) (τ : sx Y m)
    (v0 v1 v2 : Fin (n+1) × Fin (m+1)) :
    (chains (X×Y)).d 2 1 (cell σ τ ![v0,v1,v2]) =
      cell σ τ ![v1,v2] -
    cell σ τ ![v0,v2] +
    cell σ τ ![v0,v1] := by
  rw [cell,fieldSimplexChain_boundary]
  change (∑ i : Fin 3, (-1:ℝ)^i.val • fieldSimplexChain 1 (face _ i)) = _
  simp only [tile_face]
  rw [Fin.sum_univ_three]
  rw [skip3_0 v0 v1 v2,skip3_1 v0 v1 v2,skip3_2 v0 v1 v2]
  change (-1:ℝ)^0 • cell σ τ ![v1,v2] + (-1:ℝ)^1 • cell σ τ ![v0,v2] + (-1:ℝ)^2 • cell σ τ ![v0,v1] = _
  norm_num
  abel


private theorem d_cell3 {n m : ℕ} (σ : sx X n) (τ : sx Y m)
    (v0 v1 v2 v3 : Fin (n+1) × Fin (m+1)) :
    (chains (X×Y)).d 3 2 (cell σ τ ![v0,v1,v2,v3]) =
      cell σ τ ![v1,v2,v3] -
    cell σ τ ![v0,v2,v3] +
    cell σ τ ![v0,v1,v3] -
    cell σ τ ![v0,v1,v2] := by
  rw [cell,fieldSimplexChain_boundary]
  change (∑ i : Fin 4, (-1:ℝ)^i.val • fieldSimplexChain 2 (face _ i)) = _
  simp only [tile_face]
  rw [Fin.sum_univ_four]
  rw [skip4_0 v0 v1 v2 v3,skip4_1 v0 v1 v2 v3,skip4_2 v0 v1 v2 v3,skip4_3 v0 v1 v2 v3]
  change (-1:ℝ)^0 • cell σ τ ![v1,v2,v3] + (-1:ℝ)^1 • cell σ τ ![v0,v2,v3] + (-1:ℝ)^2 • cell σ τ ![v0,v1,v3] + (-1:ℝ)^3 • cell σ τ ![v0,v1,v2] = _
  norm_num
  abel


private theorem d_cell4 {n m : ℕ} (σ : sx X n) (τ : sx Y m)
    (v0 v1 v2 v3 v4 : Fin (n+1) × Fin (m+1)) :
    (chains (X×Y)).d 4 3 (cell σ τ ![v0,v1,v2,v3,v4]) =
      cell σ τ ![v1,v2,v3,v4] -
    cell σ τ ![v0,v2,v3,v4] +
    cell σ τ ![v0,v1,v3,v4] -
    cell σ τ ![v0,v1,v2,v4] +
    cell σ τ ![v0,v1,v2,v3] := by
  rw [cell,fieldSimplexChain_boundary]
  change (∑ i : Fin 5, (-1:ℝ)^i.val • fieldSimplexChain 3 (face _ i)) = _
  simp only [tile_face]
  rw [Fin.sum_univ_five]
  rw [skip5_0 v0 v1 v2 v3 v4,skip5_1 v0 v1 v2 v3 v4,skip5_2 v0 v1 v2 v3 v4,skip5_3 v0 v1 v2 v3 v4,skip5_4 v0 v1 v2 v3 v4]
  change (-1:ℝ)^0 • cell σ τ ![v1,v2,v3,v4] + (-1:ℝ)^1 • cell σ τ ![v0,v2,v3,v4] + (-1:ℝ)^2 • cell σ τ ![v0,v1,v3,v4] + (-1:ℝ)^3 • cell σ τ ![v0,v1,v2,v4] + (-1:ℝ)^4 • cell σ τ ![v0,v1,v2,v3] = _
  norm_num
  abel


private theorem leibniz21 (σ : sx X 2) (τ : sx Y 1) :
    (chains (X×Y)).d 3 2 (piece21 σ τ) =
      piece11 (face σ 0) τ -
    piece11 (face σ 1) τ +
    piece11 (face σ 2) τ +
    piece20 σ (face τ 0) -
    piece20 σ (face τ 1) := by
  simp only [piece21,piece11,piece20,map_sub,map_add,d_cell3,left_face,right_face,leftVertices3,rightVertices3]

  simp only [above2_0_0,above2_1_0,above3_0_0,above3_0_1,above3_1_0,above3_1_1,above3_2_0,above3_2_1]
  abel


private theorem leibniz22 (σ : sx X 2) (τ : sx Y 2) :
    (chains (X×Y)).d 4 3 (piece22 σ τ) =
      piece12 (face σ 0) τ -
    piece12 (face σ 1) τ +
    piece12 (face σ 2) τ +
    piece21 σ (face τ 0) -
    piece21 σ (face τ 1) +
    piece21 σ (face τ 2) := by
  simp only [piece22,piece12,piece21,map_sub,map_add,d_cell4,left_face,right_face,leftVertices4,rightVertices4]

  simp only [above3_0_0,above3_0_1,above3_1_0,above3_1_1,above3_2_0,above3_2_1]
  abel


private theorem leibniz11 (σ : sx X 1) (τ : sx Y 1) :
    (chains (X×Y)).d 2 1 (piece11 σ τ) =
      piece01 (face σ 0) τ -
    piece01 (face σ 1) τ -
    piece10 σ (face τ 0) +
    piece10 σ (face τ 1) := by
  simp only [piece11,piece01,piece10,map_sub,d_cell2,left_face,right_face,leftVertices2,rightVertices2]

  simp only [above2_0_0,above2_1_0]
  abel
private abbrev CS := (singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)

def cross11 (τ : sx Y 1) : (chains X).X 1 →ₗ[ℝ] (chains (X×Y)).X 2 :=
  (fieldSingularChainBasis (k:=ℝ) (X:=X) 1).constr ℕ (fun σ => piece11 σ τ)
def cross12 (τ : sx Y 2) : (chains X).X 1 →ₗ[ℝ] (chains (X×Y)).X 3 :=
  (fieldSingularChainBasis (k:=ℝ) (X:=X) 1).constr ℕ (fun σ => piece12 σ τ)
def cross21 (τ : sx Y 1) : (chains X).X 2 →ₗ[ℝ] (chains (X×Y)).X 3 :=
  (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).constr ℕ (fun σ => piece21 σ τ)
def cross22 (τ : sx Y 2) : (chains X).X 2 →ₗ[ℝ] (chains (X×Y)).X 4 :=
  (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).constr ℕ (fun σ => piece22 σ τ)

private theorem on11 (σ : sx X 1) (τ : sx Y 1) :
    cross11 τ (fieldSimplexChain 1 σ) = piece11 σ τ := by
  rw [← fieldSingularChainBasis_apply]
  exact (fieldSingularChainBasis (k:=ℝ) (X:=X) 1).constr_basis ℕ _ σ
private theorem on12 (σ : sx X 1) (τ : sx Y 2) :
    cross12 τ (fieldSimplexChain 1 σ) = piece12 σ τ := by
  rw [← fieldSingularChainBasis_apply]
  exact (fieldSingularChainBasis (k:=ℝ) (X:=X) 1).constr_basis ℕ _ σ
private theorem on21 (σ : sx X 2) (τ : sx Y 1) :
    cross21 τ (fieldSimplexChain 2 σ) = piece21 σ τ := by
  rw [← fieldSingularChainBasis_apply]
  exact (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).constr_basis ℕ _ σ
private theorem on22 (σ : sx X 2) (τ : sx Y 2) :
    cross22 τ (fieldSimplexChain 2 σ) = piece22 σ τ := by
  rw [← fieldSingularChainBasis_apply]
  exact (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).constr_basis ℕ _ σ

/-- Bound the prism formed by a surface chain and a closed singular edge. -/
theorem prism_boundary (τ : sx Y 1) (closes : face τ 0 = face τ 1) (z : (chains X).X 2) :
    (chains (X×Y)).d 3 2 (cross21 τ z) = cross11 τ ((chains X).d 2 1 z) := by
  have h : ((chains (X×Y)).d 3 2).hom.comp (cross21 τ) = (cross11 τ).comp ((chains X).d 2 1).hom := by
    apply (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).ext
    intro σ
    rw [fieldSingularChainBasis_apply]
    change (chains (X×Y)).d 3 2 (cross21 τ _) = cross11 τ ((chains X).d 2 1 _)
    rw [on21,leibniz21,fieldSimplexChain_boundary_two]
    simp only [map_sub,map_add,on11,closes]
    abel
  exact LinearMap.congr_fun h z

/-- Bound the product of two triangles. The two positive circle edges may
coincide even though the negative edge is the double traversal. -/
theorem product_boundary (D : sx Y 2) (L L₂ : sx Y 1)
    (left : face D 0 = L) (middle : face D 1 = L₂) (right : face D 2 = L)
    (z : (chains X).X 2) :
    (chains (X×Y)).d 4 3 (cross22 D z) =
      cross12 D ((chains X).d 2 1 z) + cross21 L z - cross21 L₂ z + cross21 L z := by
  have h : ((chains (X×Y)).d 4 3).hom.comp (cross22 D) =
      (cross12 D).comp ((chains X).d 2 1).hom + cross21 L - cross21 L₂ + cross21 L := by
    apply (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).ext
    intro σ
    rw [fieldSingularChainBasis_apply]
    change (chains (X×Y)).d 4 3 (cross22 D _) = cross12 D ((chains X).d 2 1 _) +
      cross21 L _ - cross21 L₂ _ + cross21 L _
    rw [on22,leibniz22,fieldSimplexChain_boundary_two]
    simp only [map_sub,map_add,on12,on21,left,middle,right]
  exact LinearMap.congr_fun h z

section Naturality
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
abbrev push {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X,X')) {n : ℕ}
    (σ : sx X n) := (TopCat.toSSet.map (TopCat.ofHom f)).app _ σ

private theorem push_basis {n : ℕ} (f : C(X,X')) (σ : sx X n) :
    (CS.map (TopCat.ofHom f)).f n (fieldSimplexChain n σ) = fieldSimplexChain n (push f σ) :=
  ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.obj (TopCat.of X')) (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℝ ℝ) σ) (1:ℝ)

private theorem push_cell {n m k : ℕ} (f : C(X,X')) (g : C(Y,Y')) (σ : sx X n)
    (τ : sx Y m) (v : Fin (k+1) → Fin (n+1) × Fin (m+1)) :
    (CS.map (TopCat.ofHom (f.prodMap g))).f k (cell σ τ v) = cell (push f σ) (push g τ) v := by
  exact push_basis (f.prodMap g) (tile σ τ v)

theorem map_square (f : C(X,X')) (g : C(Y,Y')) (σ : sx X 1) (τ : sx Y 1) :
    (CS.map (TopCat.ofHom (f.prodMap g))).f 2 (cross11 τ (fieldSimplexChain 1 σ)) =
      cross11 (push g τ) (fieldSimplexChain 1 (push f σ)) := by
  simp only [on11,piece11,map_sub,push_cell]

theorem map_edge_triangle (f : C(X,X')) (g : C(Y,Y')) (σ : sx X 1) (τ : sx Y 2) :
    (CS.map (TopCat.ofHom (f.prodMap g))).f 3 (cross12 τ (fieldSimplexChain 1 σ)) =
      cross12 (push g τ) (fieldSimplexChain 1 (push f σ)) := by
  simp only [on12,piece12,map_add,map_sub,push_cell]

theorem map_fiber_prism (g : C(Y,Y')) (τ : sx Y 1) (w : (chains X).X 2) :
    (CS.map (TopCat.ofHom ((ContinuousMap.id X).prodMap g))).f 3 (cross21 τ w) =
      cross21 (push g τ) w := by
  have h : ((CS.map (TopCat.ofHom ((ContinuousMap.id X).prodMap g))).f 3).hom.comp
      (cross21 τ) = cross21 (push g τ) := by
    apply (fieldSingularChainBasis (k:=ℝ) (X:=X) 2).ext
    intro σ
    rw [fieldSingularChainBasis_apply]
    change (CS.map (TopCat.ofHom ((ContinuousMap.id X).prodMap g))).f 3 (cross21 τ _) = cross21 _ _
    simp only [on21,piece21,map_add,map_sub,push_cell]
    rfl
  exact LinearMap.congr_fun h w
end Naturality

open TorusSquare

private def modAngle : C(ℝ,Angle) := ⟨(↑),AddCircle.continuous_mk' (1:ℝ)⟩

def angleArc {n : ℕ} (a : Fin (n+1) → ℝ) : sx Angle n :=
  push modAngle (affineSingularSimplex a)

def oneTurn : sx Angle 1 := angleArc ![0,1]
def twoTurns : sx Angle 1 := angleArc ![0,2]
def turnTriangle : sx Angle 2 := angleArc ![0,1,2]

private theorem arc_face {n : ℕ} (a : Fin (n+2) → ℝ) (i : Fin (n+2)) :
    face (angleArc a) i = angleArc (a ∘ i.succAbove) := by
  apply ((TopCat.of Angle).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  exact congrArg modAngle (DFunLike.congr_fun (affineSimplex_comp_map a i.succAbove) p)

theorem turn_endpoints : face oneTurn 0 = face oneTurn 1 := by
  rw [oneTurn,arc_face,arc_face]
  apply ((TopCat.of Angle).toSSetObjEquiv (op ⦋0⦌)).injective
  ext p : 1
  obtain rfl := Subsingleton.elim p (Convexity.StdSimplex.single (0:Fin 1))
  change modAngle (affineSimplex _ (.single (0:Fin 1))) = modAngle (affineSimplex _ (.single (0:Fin 1)))
  rw [affineSimplex_vertex,affineSimplex_vertex]
  exact AddCircle.coe_period (1:ℝ)

theorem edges_of_turn_triangle :
    face turnTriangle 0 = oneTurn ∧ face turnTriangle 1 = twoTurns ∧ face turnTriangle 2 = oneTurn := by
  simp only [turnTriangle,arc_face]
  refine ⟨?_,rfl,rfl⟩
  apply ((TopCat.of Angle).toSSetObjEquiv (op ⦋1⦌)).injective
  ext p : 1
  change ((affineSimplex ![(1:ℝ),2] p : ℝ):Angle) = (affineSimplex ![(0:ℝ),1] p : Angle)
  have z : affineSimplex ![(1:ℝ),2] p = affineSimplex ![(0:ℝ),1] p + 1 := by
    change (∑ i : Fin 2, p.weights i • (![(1:ℝ),2] : Fin 2 → ℝ) i) =
      (∑ i : Fin 2, p.weights i • (![(0:ℝ),1] : Fin 2 → ℝ) i) + 1
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      smul_eq_mul,mul_one,mul_zero,zero_add]
    linarith [p.total_fin_two]
  rw [z,AddCircle.coe_add_period]

theorem square_product :
    cross11 oneTurn (fieldSimplexChain (k:=ℝ) 1 oneTurn) = squareChain := by
  have coord {n : ℕ} (v : Fin (n+1) → Fin 2 × Fin 2) :
      cell oneTurn oneTurn v = polygon (fun i => ((![0,1] : Fin 2 → ℝ) (v i).1,
        (![0,1] : Fin 2 → ℝ) (v i).2)) := by
    apply congrArg (fieldSimplexChain n)
    apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
    ext p : 1
    apply Prod.ext
    · apply congrArg modAngle
      have h := DFunLike.congr_fun (affineSimplex_comp_map (![0,1]:Fin 2 → ℝ) (fun j => (v j).1)) p
      refine h.trans ?_
      change (∑ i, p.weights i • (![0,1] : Fin 2 → ℝ) (v i).1) =
        (LinearMap.fst ℝ ℝ ℝ) (∑ i, p.weights i • ((![0,1] : Fin 2 → ℝ) (v i).1,
          (![0,1] : Fin 2 → ℝ) (v i).2))
      simp only [map_sum,map_smul,LinearMap.fst_apply]
    · apply congrArg modAngle
      have h := DFunLike.congr_fun (affineSimplex_comp_map (![0,1]:Fin 2 → ℝ) (fun j => (v j).2)) p
      refine h.trans ?_
      change (∑ i, p.weights i • (![0,1] : Fin 2 → ℝ) (v i).2) =
        (LinearMap.snd ℝ ℝ ℝ) (∑ i, p.weights i • ((![0,1] : Fin 2 → ℝ) (v i).1,
          (![0,1] : Fin 2 → ℝ) (v i).2))
      simp only [map_sum,map_smul,LinearMap.snd_apply]
  simp only [on11,piece11,coord,squareChain,triangle]
  congr 1

end RicciFlow.Geometrization.SingularShuffle

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization
open MixedPrimeTorus TorusSquare ProductFiber RadialProduct SingularShuffle
open Opposite Simplicial
open scoped Topology

namespace RicciFlow.Geometrization.ProductRelativeClass

private abbrev X := TopCat.of P
private abbrev A := TopCat.of productRim
private abbrev CS := (singularChainComplexFunctor (ModuleCat ℝ)).obj coeff
private abbrev C₀ := CS.obj X
private abbrev C₁ := CS.obj A
private abbrev Cᵣ := relativeChainComplex X productRim coeff
private abbrev inc := relativeInclusion X productRim coeff
private abbrev πₚ := relativeProjection X productRim coeff
private abbrev f := TopCat.ofHom (fiberSquare (F:=Fsquare))
private abbrev hf := square_preserves_rim squareRim
private abbrev Rf := relativeChainMap coeff f hf
private abbrev hturn := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
private def turnMap : C(Angle,Circle) := ⟨hturn,hturn.continuous⟩
private def baseMap := squareRim.comp turnMap
private def chart : TopCat.of Torus ⟶ A :=
  (TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=A)
    (((squareRim_is_boundary.1.isEmbedding.comp hturn.isEmbedding).prodMap
      hturn.isEmbedding).toHomeomorph)).hom
private abbrev em := CS.map chart
private abbrev qm := CS.map (TopCat.ofHom (rimTorus squareRim))

private theorem chart_inclusion : em ≫ inc = qm := by
  let ι := TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(productRim,P))
  have he : chart ≫ ι = TopCat.ofHom (rimTorus squareRim) := by ext v : 1; rfl
  exact (CS.map_comp chart ι).symm.trans (congrArg CS.map he)

private theorem through_rim (n : ℕ) (v : TorusSquare.K.X n) :
    inc.f n (em.f n v) = qm.f n v :=
  ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n) chart_inclusion) v

private theorem rim_quotient (n : ℕ) (v : TorusSquare.K.X n) :
    πₚ.f n (qm.f n v) = 0 := by
  rw [← through_rim]
  exact ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n)
    (relativeInclusion_projection X productRim coeff)) _

private abbrev L := RadialProduct.circleLoop
private abbrev D := push turnMap turnTriangle
private abbrev L₂ := push turnMap twoTurns
private def squaring : C(Circle,Circle) := ⟨fun v => v^2,continuous_id.pow 2⟩

private theorem doubles_loop : push squaring L = L₂ := by
  apply ((TopCat.of Circle).toSSetObjEquiv (op ⦋1⦌)).injective
  ext p : 1
  have eq : affineSimplex ![(0:ℝ),2] p =
      affineSimplex ![(0:ℝ),1] p + affineSimplex ![(0:ℝ),1] p := by
    change (∑ i : Fin 2, p.weights i • (![(0:ℝ),2] : Fin 2 → ℝ) i) = _
    change _ = (∑ i : Fin 2, p.weights i • (![(0:ℝ),1] : Fin 2 → ℝ) i) +
      (∑ i : Fin 2, p.weights i • (![(0:ℝ),1] : Fin 2 → ℝ) i)
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul,
      mul_zero,zero_add,mul_one]
    ring
  change (hturn (affineSimplex ![(0:ℝ),1] p : Angle))^2 =
    hturn (affineSimplex ![(0:ℝ),2] p : Angle)
  rw [eq,AddCircle.coe_add]
  simp only [hturn,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,pow_two]

private theorem chain_witnesses :
    ∃ z : C₀.X 3, ∃ w : C₀.X 4, ∃ c : TorusSquare.K.X 3,
      C₀.d 3 2 z = -(qm.f 2 squareChain) ∧
        C₀.d 4 3 w = -(qm.f 3 c) + z - (CS.map f).f 3 z + z := by
  obtain ⟨Ω,hΩ⟩ := clockwise_surface_filling
  let z := cross21 L Ω
  let w := cross22 D Ω
  let c := cross12 turnTriangle (fieldSimplexChain (k:=ℝ) 1 oneTurn)
  have sc : cross11 L (fieldSimplexChain (k:=ℝ) 1 rimLoop) = qm.f 2 squareChain := by
    rw [← square_product]
    exact (map_square baseMap turnMap oneTurn oneTurn).symm
  have tc : cross12 D (fieldSimplexChain (k:=ℝ) 1 rimLoop) = qm.f 3 c :=
    (map_edge_triangle baseMap turnMap oneTurn turnTriangle).symm
  have ep : face L 0 = face L 1 := congrArg (push turnMap) turn_endpoints
  have ⟨left,middle,right⟩ := edges_of_turn_triangle
  have fz : (CS.map f).f 3 z = cross21 L₂ Ω := by
    change (CS.map (TopCat.ofHom ((ContinuousMap.id Fsquare).prodMap squaring))).f 3
      (cross21 L Ω) = _
    rw [map_fiber_prism,doubles_loop]
  refine ⟨z,w,c,?_,?_⟩
  · exact (prism_boundary L ep Ω).trans (by rw [hΩ,map_neg,sc])
  · have dw := product_boundary D L L₂ (congrArg (push turnMap) left)
      (congrArg (push turnMap) middle) (congrArg (push turnMap) right) Ω
    rw [hΩ,map_neg,tc,← fz] at dw
    exact dw

private def span {V : ModuleCat ℝ} (v : V) : coeff ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V v)

private theorem from_one {V : ModuleCat ℝ} (v : V) : (span v) (1:ℝ) = v :=
  LinearMap.toSpanSingleton_apply_one ℝ V v

/-- Construct a nonzero relative class for the actual product and rim. Its
oriented boundary is the negative counterclockwise square, circle squaring
doubles the class, and its genuine relative simplicial seminorm is zero. -/
theorem product_cycle_degree_two :
    ∃ u : SimplicialVolume.homology (TopCat.of (Fsquare × Circle)) productRim 3,
      relativeConnecting (TopCat.of (Fsquare × Circle)) productRim coeff 2 u = -orientedRim ∧
      u ≠ 0 ∧
      relativeHomologyMap coeff (TopCat.ofHom (fiberSquare (F:=Fsquare)))
        (square_preserves_rim squareRim) 3 u = (2:ℝ) • u ∧
      SimplicialVolume.relativeNorm u = 0 := by
  obtain ⟨z,w,c,dz,dw⟩ := chain_witnesses
  let b := -(em.f 2 squareChain)
  have db : inc.f 2 b = C₀.d 3 2 z :=
    ((inc.f 2).hom.map_neg _).trans ((congrArg Neg.neg (through_rim 2 squareChain)).trans dz.symm)
  let Z := span z
  let B := span b
  have cz : (Z ≫ πₚ.f 3) ≫ Cᵣ.d 3 2 = 0 := by
    have hz := ConcreteCategory.congr_hom (πₚ.comm 3 2) z
    change Cᵣ.d 3 2 (πₚ.f 3 z) = πₚ.f 2 (C₀.d 3 2 z) at hz
    have hz' : Cᵣ.d 3 2 (πₚ.f 3 z) = 0 :=
      hz.trans (by rw [dz,map_neg,rim_quotient,neg_zero])
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro r
    change Cᵣ.d 3 2 (πₚ.f 3 (r • z)) = 0
    rw [map_smul,map_smul,hz',smul_zero]
  have cb : B ≫ inc.f 2 = Z ≫ C₀.d 3 2 := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro r
    change inc.f 2 (r • b) = C₀.d 3 2 (r • z)
    rw [map_smul,map_smul,db]
  let zc := Cᵣ.liftCycles (Z ≫ πₚ.f 3) 2 (by simp) cz (1:ℝ)
  let u := Cᵣ.homologyπ 3 zc
  have zc_chain : Cᵣ.iCycles 3 zc = πₚ.f 3 z := by
    have h := ConcreteCategory.congr_hom (Cᵣ.liftCycles_i (Z ≫ πₚ.f 3) 2 (by simp) cz) (1:ℝ)
    exact h.trans (congrArg (πₚ.f 3) (from_one z))
  have cb₀ : B ≫ C₁.d 2 1 = 0 := by
    rw [← CategoryTheory.cancel_mono (inc.f 1),Category.assoc,← inc.comm,
      reassoc_of% cb,HomologicalComplex.d_comp_d,CategoryTheory.Limits.comp_zero,
      CategoryTheory.Limits.zero_comp]
  let bc := C₁.liftCycles B 1 (by simp) cb₀ (1:ℝ)
  have bc_chain : C₁.iCycles 2 bc = b :=
    (ConcreteCategory.congr_hom (C₁.liftCycles_i B 1 (by simp) cb₀) (1:ℝ)).trans (from_one b)
  have boundary : relativeConnecting X productRim coeff 2 u = -orientedRim := by
    obtain ⟨t,ht,rep⟩ := square_representative
    have rb : bc = -HomologicalComplex.cyclesMap em 2 t := by
      apply (ModuleCat.mono_iff_injective (C₁.iCycles 2)).mp inferInstance
      rw [bc_chain,map_neg]
      exact congrArg Neg.neg (((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i em 2) t).trans
        (congrArg (em.f 2) ht)).symm)
    have connect := (relativeShortExact X productRim coeff).δ_eq 3 2 (by simp) (Z ≫ πₚ.f 3)
      cz Z rfl B cb 1 (by simp)
    have out : relativeConnecting X productRim coeff 2 u = C₁.homologyπ 2 bc :=
      ConcreteCategory.congr_hom connect (1:ℝ)
    have nat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality em 2) t
    rw [rb,map_neg] at out
    refine out.trans (congrArg Neg.neg ?_)
    exact nat.symm.trans (congrArg (HomologicalComplex.homologyMap em 2) rep)
  have nonzero : u ≠ 0 := by
    intro hu
    have eq : -orientedRim = 0 := boundary.symm.trans ((congrArg
      (relativeConnecting X productRim coeff 2) hu).trans ((relativeConnecting X productRim coeff 2).hom.map_zero))
    exact quarter_rim_nonzero (neg_eq_zero.mp eq)
  have degree : relativeHomologyMap coeff f hf 3 u = (2:ℝ) • u := by
    have pmap := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 3)
      (relativeProjection_chainMap coeff f hf)) z
    have pchain : Rf.f 3 (πₚ.f 3 z) = πₚ.f 3 ((CS.map f).f 3 z) := pmap
    have wchain : (Cᵣ.d 4 3) (πₚ.f 4 w) =
        πₚ.f 3 z - πₚ.f 3 ((CS.map f).f 3 z) + πₚ.f 3 z := by
      have h := ConcreteCategory.congr_hom (πₚ.comm 4 3) w
      change (Cᵣ.d 4 3) (πₚ.f 4 w) = πₚ.f 3 (C₀.d 4 3 w) at h
      exact h.trans (by rw [dw,map_add,map_sub,map_add,map_neg,rim_quotient,neg_zero,zero_add])
    have diff : HomologicalComplex.cyclesMap Rf 3 zc - (2:ℝ) • zc =
        Cᵣ.toCycles 4 3 (-(πₚ.f 4 w)) := by
      apply (ModuleCat.mono_iff_injective (Cᵣ.iCycles 3)).mp inferInstance
      rw [map_sub,map_smul]
      have hleft := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Rf 3) zc
      have hright := ConcreteCategory.congr_hom (Cᵣ.toCycles_i 4 3) (-(πₚ.f 4 w))
      change Cᵣ.iCycles 3 (HomologicalComplex.cyclesMap Rf 3 zc) =
        Rf.f 3 (Cᵣ.iCycles 3 zc) at hleft
      change Cᵣ.iCycles 3 (Cᵣ.toCycles 4 3 (-(πₚ.f 4 w))) = Cᵣ.d 4 3 (-(πₚ.f 4 w)) at hright
      rw [hleft,hright,zc_chain,pchain,map_neg,wchain,two_smul]
      abel
    have na := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Rf 3) zc
    have zero := ConcreteCategory.congr_hom (Cᵣ.toCycles_comp_homologyπ 4 3) (-(πₚ.f 4 w))
    have d0 : Cᵣ.homologyπ 3 (HomologicalComplex.cyclesMap Rf 3 zc - (2:ℝ) • zc) = 0 :=
      (congrArg (Cᵣ.homologyπ 3) diff).trans zero
    rw [map_sub,map_smul] at d0
    exact na.trans (sub_eq_zero.mp d0)
  exact ⟨u,boundary,nonzero,degree,SimplicialVolume.vanishes_of_self_map f hf u 2 (by norm_num) degree⟩


end RicciFlow.Geometrization.ProductRelativeClass

end


noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology
open RicciFlow.Geometrization MixedPrimeTorus ProductFiber TorusSquare
namespace RicciFlow.Geometrization.ProductRelativeClass
/-- On the actual punctured product, one fixed nonzero relative class has
representatives obtained by iterating the circle-squaring map. For every
positive tolerance, some representative in this same sequence is smaller. -/
theorem arbitrarily_small_product_chains :
    ∃ u : SimplicialVolume.homology (TopCat.of (Fsquare × Circle)) productRim 3,
    ∃ c : SimplicialVolume.expression (TopCat.of (Fsquare × Circle)) 3,
      relativeConnecting (TopCat.of (Fsquare × Circle)) productRim coeff 2 u = -orientedRim ∧
      u ≠ 0 ∧
      (∀ j : ℕ, SimplicialVolume.Represents (SimplicialVolume.halfCover
        (TopCat.ofHom (fiberSquare (F:=Fsquare))) c j) u ∧
        SimplicialVolume.mass (SimplicialVolume.halfCover
          (TopCat.ofHom (fiberSquare (F:=Fsquare))) c j) = SimplicialVolume.mass c / (2:ℝ)^j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, SimplicialVolume.mass
        (SimplicialVolume.halfCover (TopCat.ofHom (fiberSquare (F:=Fsquare))) c j) < ε := by
  obtain ⟨u,hd,nonzero,degree,_⟩ := product_cycle_degree_two
  obtain ⟨c,hc⟩ := SimplicialVolume.halfCover_representatives (TopCat.ofHom fiberSquare)
    (square_preserves_rim squareRim) u degree
  refine ⟨u,c,hd,nonzero,hc,?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (SimplicialVolume.mass c / ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨j,?_⟩
  rw [(hc j).2,div_lt_iff₀ (by positivity)]
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp hj
end RicciFlow.Geometrization.ProductRelativeClass

end

end

section
namespace RicciFlow.Geometrization.TorusSquare
/-- A deck translation leaves a projected singular triangle unchanged. -/
theorem translated_triangle (u v w a : Plane) (ha : project a = 0) :
    triangle (u+a) (v+a) (w+a) = triangle u v w := tri_move u v w a ha
/-- Signed boundary of an affine tetrahedron projected to the torus. -/
theorem boundary_tetrahedron (a b c d : Plane) : K.d 3 2 (tetrahedron a b c d) =
    triangle b c d - triangle a c d + triangle a b d - triangle a b c := d_tet a b c d
/-- The positive oriented square class has the indicated two-triangle chain representative. -/
theorem squareClass_representative : ∃ z : K.cycles 2, K.iCycles 2 z = squareChain ∧
    K.homologyπ 2 z = squareClass := ⟨squareCycle,square_cycle_chain,rfl⟩
end RicciFlow.Geometrization.TorusSquare

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare
open Opposite Simplicial
open scoped Topology
namespace RicciFlow.Geometrization.TorusMatrix

abbrev Lattice := ℤ × ℤ
def lift (p : Lattice) : Plane := (p.1,p.2)
private def horizontal : Lattice := (1,0)
private def vertical : Lattice := (0,1)

private theorem lift_add (u v : Lattice) : lift (u+v) = lift u + lift v := by
  exact Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)

private theorem integral_zero (n : ℤ) : ((n:ℝ):Angle) = 0 := by
  have h := @AddCircle.coe_zsmul ℝ _ (1:ℝ) n (1:ℝ)
  simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using h

private theorem integral_period (u : Lattice) : project (lift u) = 0 :=
  Prod.ext (integral_zero _) (integral_zero _)

private abbrev quotient := K.X 2 ⧸ LinearMap.range (K.d 3 2).hom
private abbrev modB (u : K.X 2) : quotient := Submodule.Quotient.mk u
private def ribbon (a b h : Plane) : K.X 2 :=
  triangle a b (b+h) - triangle a (a+h) (b+h)

/-- The diagonal divides a lattice parallelogram into two oriented singular triangles. -/
def parallelogram (u v : Lattice) : K.X 2 := ribbon 0 (lift u) (lift v)

private theorem split (a b c h : Plane) (hh : project h = 0) :
    modB (ribbon a c h) = modB (ribbon a b h) + modB (ribbon b c h) := by
  change modB _ = modB (ribbon a b h + ribbon b c h)
  apply (Submodule.Quotient.eq _).mpr
  let prism := tetrahedron 0 a c (c+h) - tetrahedron 0 a (a+h) (c+h) -
    tetrahedron 0 a b (b+h) + tetrahedron 0 a (a+h) (b+h) -
    tetrahedron 0 b c (c+h) + tetrahedron 0 b (b+h) (c+h) +
    tetrahedron 0 a b c - tetrahedron 0 (a+h) (b+h) (c+h)
  refine ⟨prism,?_⟩
  simp only [prism,map_add,map_sub,boundary_tetrahedron,translated_triangle a b c h hh,ribbon]
  abel

private theorem shift (a b h v : Plane) (hv : project v = 0) :
    ribbon (a+v) (b+v) h = ribbon a b h := by
  unfold ribbon
  have sa : a+v+h=a+h+v := by abel
  have sb : b+v+h=b+h+v := by abel
  rw [sa,sb,translated_triangle _ _ _ _ hv,translated_triangle _ _ _ _ hv]

private def area (u v : Lattice) := modB (parallelogram u v)

private theorem area_add (u w v : Lattice) : area (u+w) v = area u v + area w v := by
  unfold area parallelogram
  rw [lift_add,split 0 (lift u) (lift u+lift w) (lift v) (integral_period v)]
  congr 1
  apply congrArg modB
  simpa only [zero_add,add_comm (lift w) (lift u)] using
    shift 0 (lift w) (lift v) (lift u) (integral_period u)

private theorem flip (u v : Lattice) : area u v = -area v u := by
  change modB (ribbon 0 (lift u) (lift v)) = modB (-(ribbon 0 (lift v) (lift u)))
  apply congrArg modB
  simp only [ribbon,zero_add,add_comm (lift v) (lift u),neg_sub]

private theorem area_zero (v : Lattice) : area 0 v = 0 := by
  have h := area_add 0 0 v
  rw [add_zero] at h
  exact add_left_cancel (a:=area 0 v) (by simpa using h.symm)

private def column (v : Lattice) : Lattice →+ quotient where
  toFun u := area u v
  map_zero' := area_zero v
  map_add' u w := area_add u w v

private theorem decompose (u : Lattice) : u = u.1 • horizontal + u.2 • vertical := by
  apply Prod.ext <;> simp [horizontal,vertical]

private theorem expand_left (u v : Lattice) :
    area u v = u.1 • area horizontal v + u.2 • area vertical v := by
  change column v u = _
  conv_lhs => rw [decompose u]
  exact ((column v).map_add _ _).trans (congrArg₂ (·+·) ((column v).map_zsmul _ _)
    ((column v).map_zsmul _ _))

private theorem area_self (u : Lattice) : area u u = 0 := by
  change modB (ribbon 0 (lift u) (lift u)) = 0
  simp [ribbon]

private theorem unit_area : area horizontal vertical = modB squareChain := by
  unfold area parallelogram ribbon lift horizontal vertical squareChain
  apply congrArg modB
  norm_num
  rfl

/-- The parallelogram of two integral columns is congruent, modulo genuine three-boundaries,
to the signed determinant times the positive unit square. -/
theorem parallelogram_mod_boundaries (u v : Lattice) :
    modB (parallelogram u v) = ((u.1*v.2-u.2*v.1 : ℤ):ℝ) • modB squareChain := by
  change area u v = _
  have h : area horizontal v = v.2 • area horizontal vertical := by
    rw [flip horizontal v,expand_left v horizontal,area_self,flip vertical horizontal]
    simp
  have k : area vertical v = -(v.1 • area horizontal vertical) := by
    rw [flip vertical v,expand_left v vertical,area_self]
    simp
  rw [expand_left u v,h,k,unit_area]
  simp only [smul_neg,smul_smul,Int.cast_sub,Int.cast_mul]
  change _ = (((u.1:ℝ)*(v.2:ℝ)-(u.2:ℝ)*(v.1:ℝ)) • modB squareChain)
  simp only [← Int.cast_mul,← Int.cast_sub,Int.cast_smul_eq_zsmul,sub_smul]
  abel

/-- Send the coordinate loops of the torus to the two indicated integral columns. -/
def torusMap (u v : Lattice) : C(Torus,Torus) :=
  ⟨fun p => (u.1 • p.1 + v.1 • p.2, u.2 • p.1 + v.2 • p.2),by fun_prop⟩

/-- Its honest real linear lift, with the two columns acting in the same order. -/
def linearMap (u v : Lattice) : Plane →ₗ[ℝ] Plane :=
  ((u.1:ℝ) • (LinearMap.fst ℝ ℝ ℝ) + (v.1:ℝ) • (LinearMap.snd ℝ ℝ ℝ)).prod
    ((u.2:ℝ) • (LinearMap.fst ℝ ℝ ℝ) + (v.2:ℝ) • (LinearMap.snd ℝ ℝ ℝ))

theorem map_quotient (u v : Lattice) (p : Plane) :
    torusMap u v (project p) = project (linearMap u v p) := by
  have coord (a b : ℤ) : a • (p.1:Angle) + b • (p.2:Angle) = (((a:ℝ)*p.1 + (b:ℝ)*p.2 : ℝ):Angle) := by
    rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,← AddCircle.coe_add]
    simp only [zsmul_eq_mul]
  exact Prod.ext (coord _ _) (coord _ _)

private abbrev chainsMap (u v : Lattice) := ((singularChainComplexFunctor (ModuleCat ℝ)).obj coeff).map
  (TopCat.ofHom (torusMap u v))

private theorem image_polygon (u v : Lattice) {n : ℕ} (vs : Fin (n+1) → Plane) :
    (chainsMap u v).f n (polygon vs) = polygon (linearMap u v ∘ vs) := by
  have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f
    (TopCat.toSSet.obj (TopCat.of Torus)) (TopCat.toSSet.obj (TopCat.of Torus))
    (TopCat.toSSet.map (TopCat.ofHom (torusMap u v))) coeff (simplex vs)) (1:ℝ)
  refine h.trans (congrArg (fieldSimplexChain n) ?_)
  apply ((TopCat.of Torus).toSSetObjEquiv (op ⦋n⦌)).injective
  ext p : 1
  change torusMap u v (project (∑ i, p.weights i • vs i)) =
    project (∑ i, p.weights i • linearMap u v (vs i))
  rw [map_quotient,map_sum]
  simp only [map_smul]

theorem image_square (u v : Lattice) :
    (chainsMap u v).f 2 squareChain = parallelogram u v := by
  simp only [squareChain,parallelogram,ribbon,zero_add,map_sub,triangle,image_polygon]
  congr 1 <;> apply congrArg polygon <;> funext i <;> fin_cases i <;>
    apply Prod.ext <;> simp [linearMap,lift]

/-- A two-by-two integral matrix acts on the actual positive square class
by its signed determinant, without a rank or orientation-class hypothesis. -/
theorem degree_of_columns (u v : Lattice) :
    ((singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff).map (TopCat.ofHom (torusMap u v))
      squareClass = ((u.1*v.2-u.2*v.1:ℤ):ℝ) • squareClass := by
  let d : ℝ := ((u.1*v.2-u.2*v.1:ℤ):ℝ)
  obtain ⟨z,hz,hclass⟩ := squareClass_representative
  have hm : modB ((chainsMap u v).f 2 squareChain) = modB (d • squareChain) := by
    rw [image_square]
    exact parallelogram_mod_boundaries u v
  obtain ⟨q,hq⟩ := (Submodule.Quotient.eq _).mp hm
  have cyc : HomologicalComplex.cyclesMap (chainsMap u v) 2 z - d • z = K.toCycles 3 2 q := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
    rw [map_sub,map_smul,hz]
    have na := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainsMap u v) 2) z
    exact (congrArg (fun x => x-d • squareChain) (na.trans (congrArg ((chainsMap u v).f 2) hz))).trans
      (hq.symm.trans (ConcreteCategory.congr_hom (K.toCycles_i 3 2) q).symm)
  have h0 := (congrArg (K.homologyπ 2) cyc).trans
    (ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 3 2) q)
  change K.homologyπ 2 (_-_) = 0 at h0
  rw [map_sub,map_smul,sub_eq_zero,hclass] at h0
  have na := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (chainsMap u v) 2) z
  rw [← hclass]
  exact na.trans (h0.trans (congrArg (d • ·) hclass.symm))

end RicciFlow.Geometrization.TorusMatrix

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology DifferentialGeometry.Homology
open RicciFlow.Geometrization TorusSquare TorusMatrix
open scoped Topology unitInterval

namespace RicciFlow.Geometrization.TorusGluing

private theorem period (n : ℤ) : ((n:ℝ):Angle) = 0 := by
  simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using
    (@AddCircle.coe_zsmul ℝ _ (1:ℝ) n (1:ℝ))

private theorem shifted (p : Plane) (v : Lattice) : project (p+lift v) = project p := by
  change (((p.1+(v.1:ℝ):ℝ):Angle),((p.2+(v.2:ℝ):ℝ):Angle))  = ((p.1:Angle),(p.2:Angle))
  rw [AddCircle.coe_add,AddCircle.coe_add,period,period,add_zero,add_zero]

private theorem project_open : IsOpenQuotientMap project :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk

private theorem same_lift (p q : Plane) (hpq : project p = project q) :
    ∃ v : Lattice, p = q+lift v := by
  have coord (a b : ℝ) (h : (a:Angle) = (b:Angle)) : ∃ k : ℤ, a = b+k := by
    obtain ⟨k,hk⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    change k • (1:ℝ) = a-b at hk
    rw [zsmul_eq_mul,mul_one] at hk
    exact ⟨k,by linarith⟩
  obtain ⟨k,hk⟩ := coord p.1 q.1 (congrArg Prod.fst hpq)
  obtain ⟨l,hl⟩ := coord p.2 q.2 (congrArg Prod.snd hpq)
  exact ⟨(k,l),Prod.ext hk hl⟩

private structure LiftOf (f : C(Torus,Angle)) where
  value : C(Plane,ℝ)
  proj : ∀ p, (value p : Angle) = f (project p)

private theorem lift_exists (f : C(Torus,Angle)) : Nonempty (LiftOf f) := by
  let g := f.comp project
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨k,⟨_,hk⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g (0:Plane) v hv
  exact ⟨⟨k,congrFun hk⟩⟩

private theorem offset {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) :
    ∃ k : ℤ, ∀ p : Plane, g.value (p+lift v) = g.value p+k := by
  have integral (p : Plane) : g.value (p+lift v)-g.value p ∈ AddSubgroup.zmultiples (1:ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact (g.proj _).trans ((congrArg f (shifted p v)).trans (g.proj p).symm)
  let d : Plane → AddSubgroup.zmultiples (1:ℝ) := fun p => ⟨g.value (p+lift v)-g.value p,integral p⟩
  have cont : Continuous d := ((g.value.continuous.comp (continuous_id.add continuous_const)).sub
    g.value.continuous).subtype_mk _
  obtain ⟨k,hk⟩ := integral 0
  change k • (1:ℝ) = g.value (0+lift v)-g.value 0 at hk
  rw [zsmul_eq_mul,mul_one] at hk
  refine ⟨k,?_⟩
  intro p
  have const := congrArg Subtype.val (IsPreconnected.constant isPreconnected_univ cont.continuousOn
    (Set.mem_univ p) (Set.mem_univ (0:Plane)))
  change g.value (p+lift v)-g.value p = g.value (0+lift v)-g.value 0 at const
  linarith

private def jump {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) : ℤ := (offset g v).choose

private theorem jump_law {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) (p : Plane) :
    g.value (p+lift v) = g.value p+(jump g v:ℝ) := (offset g v).choose_spec p

private def winding {f : C(Torus,Angle)} (g : LiftOf f) : Lattice →+ ℤ where
  toFun v := jump g v
  map_zero' := by
    have h := jump_law g 0 (0:Plane)
    have hz : lift 0 = 0 := by ext <;> simp [lift]
    rw [hz,add_zero] at h
    exact_mod_cast (show ((jump g 0 : ℤ):ℝ) = 0 by linarith)
  map_add' u v := by
    have hab := jump_law g (u+v) (0:Plane)
    have ha := jump_law g u (0:Plane)
    have hb := jump_law g v (lift u)
    have eq : lift (u+v)=lift u+lift v := Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
    rw [zero_add,eq] at hab
    rw [zero_add] at ha
    exact_mod_cast (show ((jump g (u+v):ℤ):ℝ) =
      ((jump g u:ℤ):ℝ) + ((jump g v:ℤ):ℝ) by linarith)

private theorem winding_values {f : C(Torus,Angle)} (g : LiftOf f) (v : Lattice) :
    winding g v = v.1 * winding g (1,0) + v.2 * winding g (0,1) := by
  have h : v = v.1 • ((1,0):Lattice) + v.2 • ((0,1):Lattice) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  rfl

private def representative (x : Torus) : Plane :=
  ((QuotientAddGroup.mk_surjective x.1).choose,(QuotientAddGroup.mk_surjective x.2).choose)

private theorem representative_proj (x : Torus) : project (representative x) = x :=
  Prod.ext (QuotientAddGroup.mk_surjective x.1).choose_spec (QuotientAddGroup.mk_surjective x.2).choose_spec

/-- A circle coordinate of any continuous torus map is its two integer windings
plus a globally defined continuous real-valued error modulo one. -/
theorem linear_coordinate (f : C(Torus,Angle)) :
    ∃ a b : ℤ, ∃ e : C(Torus,ℝ), ∀ x : Torus,
      f x = a • x.1 + b • x.2 + (e x : Angle) := by
  obtain ⟨g⟩ := lift_exists f
  let a := winding g (1,0)
  let b := winding g (0,1)
  let residual (p : Plane) := g.value p-(a:ℝ)*p.1-(b:ℝ)*p.2
  have periodic (p : Plane) (v : Lattice) : residual (p+lift v) = residual p := by
    have inc : g.value (p+lift v) = g.value p+(winding g v:ℝ) := (offset g v).choose_spec p
    have hv : (winding g v:ℝ) = (v.1:ℝ)*a+(v.2:ℝ)*b := by
      exact_mod_cast winding_values g v
    change g.value (p+lift v) -(a:ℝ)*(p.1+(v.1:ℝ))-(b:ℝ)*(p.2+(v.2:ℝ)) = _
    rw [inc,hv]
    dsimp only [residual]
    ring
  have desc (p : Plane) : residual (representative (project p)) = residual p := by
    obtain ⟨v,hv⟩ := same_lift (representative (project p)) p (representative_proj (project p))
    rw [hv,periodic]
  let e : C(Torus,ℝ) := ⟨fun p => residual (representative p),by
    apply project_open.isQuotientMap.continuous_iff.mpr
    have cont : Continuous residual := (g.value.continuous.sub (continuous_const.mul continuous_fst)).sub
      (continuous_const.mul continuous_snd)
    exact cont.congr (fun p => (desc p).symm)⟩
  refine ⟨a,b,e,?_⟩
  intro x
  let p := representative x
  have hp : project p = x := representative_proj x
  have rel : g.value p = (a:ℝ)*p.1+(b:ℝ)*p.2+e x := by change g.value p = _ + (g.value p-_-_);ring
  calc
    f x = (g.value p : Angle) := (congrArg f hp).symm.trans (g.proj p).symm
    _ = a • x.1+b • x.2+(e x:Angle) := by
      rw [rel,← hp]
      change (((a:ℝ)*p.1+(b:ℝ)*p.2+e (project p):ℝ):Angle) =
        a • (p.1:Angle) + b • (p.2:Angle) + (e (project p):Angle)
      rw [AddCircle.coe_add,AddCircle.coe_add,← AddCircle.coe_zsmul,← AddCircle.coe_zsmul]
      simp only [zsmul_eq_mul]

private abbrev H := (singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff

/-- Shrink the periodic real-valued error. This homotopy takes an actual continuous torus map
to the linear map with the same lifted displacements around the two coordinate loops. -/
theorem linearization (f : C(Torus,Torus)) :
    ∃ u v : Lattice, Nonempty (ContinuousMap.Homotopy f (torusMap u v)) := by
  obtain ⟨a,c,e₁,he₁⟩ := linear_coordinate (ContinuousMap.fst.comp f)
  obtain ⟨b,d,e₂,he₂⟩ := linear_coordinate (ContinuousMap.snd.comp f)
  let u : Lattice := (a,b)
  let v : Lattice := (c,d)
  let lin := torusMap u v
  refine ⟨u,v,⟨{
    toFun := fun p => lin p.2 + project (((1-(p.1:ℝ)) • e₁ p.2),((1-(p.1:ℝ)) • e₂ p.2))
    continuous_toFun := (lin.continuous.comp continuous_snd).add (project.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e₁.continuous.comp continuous_snd)).prodMk
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (e₂.continuous.comp continuous_snd))))
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    apply Prod.ext
    · change a • x.1+c • x.2 + (((1-(0:ℝ)) • e₁ x:ℝ):Angle) = (f x).1
      rw [sub_zero,one_smul]
      exact (he₁ x).symm
    · change b • x.1+d • x.2 + (((1-(0:ℝ)) • e₂ x:ℝ):Angle) = (f x).2
      rw [sub_zero,one_smul]
      exact (he₂ x).symm
  · intro x
    apply Prod.ext <;> change _ + (((1-(1:ℝ)) • _:ℝ):Angle) = _ <;>
      rw [sub_self,zero_smul,AddCircle.coe_zero,add_zero]

/-- The same integer columns give both the actual map up to homotopy and its exact
action on the positive square class. Arbitrary continuous parametrizations are allowed. -/
theorem continuous_map_degree (f : C(Torus,Torus)) :
    ∃ u v : Lattice, Nonempty (ContinuousMap.Homotopy f (torusMap u v)) ∧
      H.map (TopCat.ofHom f) squareClass = ((u.1*v.2-u.2*v.1:ℤ):ℝ) • squareClass := by
  obtain ⟨u,v,⟨h⟩⟩ := linearization f
  have h' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom (torusMap u v)) := h
  exact ⟨u,v,⟨h⟩,(ConcreteCategory.congr_hom
    (h'.congr_homologyMap_singularChainComplexFunctor coeff 2) squareClass).trans
      (degree_of_columns u v)⟩

abbrev homeoMap (h : Torus ≃ₜ Torus) : C(Torus,Torus) := ⟨h,h.continuous⟩

/-- A genuine torus gluing homeomorphism has determinant +1 or −1 in its
winding coordinates. Its induced map carries the whole oriented class with that sign. -/
theorem homeomorphism_square_orientation (h : Torus ≃ₜ Torus) :
    ∃ u v : Lattice, Nonempty (ContinuousMap.Homotopy (homeoMap h) (torusMap u v)) ∧
      (u.1*v.2-u.2*v.1=1 ∨ u.1*v.2-u.2*v.1= -1) ∧
      H.map (TopCat.ofHom (homeoMap h)) squareClass =
        ((u.1*v.2-u.2*v.1:ℤ):ℝ) • squareClass := by
  obtain ⟨u,v,hom,deg⟩ := continuous_map_degree (homeoMap h)
  obtain ⟨s,t,_,invdeg⟩ := continuous_map_degree (homeoMap h.symm)
  let d := u.1*v.2-u.2*v.1
  let d' := s.1*t.2-s.2*t.1
  let iso := TopCat.isoOfHomeo (X:=TopCat.of Torus) (Y:=TopCat.of Torus) h
  have hround := ConcreteCategory.congr_hom ((H.mapIso iso).hom_inv_id) squareClass
  change H.map (TopCat.ofHom (homeoMap h.symm)) (H.map (TopCat.ofHom (homeoMap h))
    squareClass) = squareClass at hround
  let inv : K.homology 2 →ₗ[ℝ] K.homology 2 := (H.map (TopCat.ofHom (homeoMap h.symm))).hom
  let forward : K.homology 2 →ₗ[ℝ] K.homology 2 := (H.map (TopCat.ofHom (homeoMap h))).hom
  have rd : forward squareClass = (d:ℝ) • squareClass := deg
  have ri : inv squareClass = (d':ℝ) • squareClass := invdeg
  have hmul : ((d:ℝ)*(d':ℝ)) • squareClass = squareClass := by
    change inv (forward squareClass) = squareClass at hround
    rw [rd,inv.map_smul,ri,smul_smul] at hround
    exact hround
  have hreal : (d:ℝ)*(d':ℝ)=1 := smul_left_injective ℝ squareClass_ne_zero
    (hmul.trans (one_smul ℝ squareClass).symm)
  have hint : d*d'=1 := by exact_mod_cast hreal
  exact ⟨u,v,hom,Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨d',hint⟩),deg⟩

/-- Three actual torus maps illustrate orientation preservation, reversal, and a rank-one collapse. -/
theorem sample_gluings :
    H.map (TopCat.ofHom (torusMap (2,1) (1,1))) squareClass = squareClass ∧
    H.map (TopCat.ofHom (torusMap (2,1) (1,0))) squareClass = -squareClass ∧
    H.map (TopCat.ofHom (torusMap (1,2) (2,4))) squareClass = 0 := by
  refine ⟨?_,?_,?_⟩ <;> rw [degree_of_columns] <;> norm_num <;> rfl

end RicciFlow.Geometrization.TorusGluing

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusGluing
open scoped Topology
namespace RicciFlow.Geometrization.TorusSeam
abbrev CS := (singularChainComplexFunctor (ModuleCat ℝ)).obj coeff
abbrev H₂ := (singularHomologyFunctor (ModuleCat ℝ) 2).obj coeff
abbrev Tor := TopCat.of Torus

/-- Equal represented two-classes differ by the boundary of one genuine finite singular chain. -/
theorem correcting_chain (J : ChainComplex (ModuleCat ℝ) ℕ) (x y : J.cycles 2)
    (same : J.homologyπ 2 x = J.homologyπ 2 y) :
    ∃ q : J.X 3, J.d 3 2 q = J.iCycles 2 x-J.iCycles 2 y := by
  let S := CategoryTheory.ShortComplex.mk (J.toCycles 3 2) (J.homologyπ 2)
    (J.toCycles_comp_homologyπ 3 2)
  have ex : S.Exact := S.exact_of_g_is_cokernel (J.homologyIsCokernel 3 2 (by simp))
  have zero : J.homologyπ 2 (x-y) = 0 := ((J.homologyπ 2).hom.map_sub x y).trans (sub_eq_zero.mpr same)
  obtain ⟨q,hq⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff S).mp ex (x-y) zero
  have h := ConcreteCategory.congr_hom (J.toCycles_i 3 2) q
  exact ⟨q,h.symm.trans ((congrArg (J.iCycles 2) hq).trans ((J.iCycles 2).hom.map_sub x y))⟩

/-- A torus gluing takes the chosen square chain to its signed value plus
an actual boundary. The correcting chain need not be supported on a triangulation. -/
theorem homeomorphism_square_chain (h : Torus ≃ₜ Torus) :
    ∃ d : ℤ, ∃ q : K.X 3, (d=1 ∨ d= -1) ∧
      K.d 3 2 q = (CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain -
        (d:ℝ) • squareChain := by
  obtain ⟨u,v,_,sign,deg⟩ := homeomorphism_square_orientation h
  let d := u.1*v.2-u.2*v.1
  let m := CS.map (TopCat.ofHom (homeoMap h))
  obtain ⟨z,hz,hrep⟩ := squareClass_representative
  have same : K.homologyπ 2 (HomologicalComplex.cyclesMap m 2 z) = K.homologyπ 2 ((d:ℝ) • z) := by
    have na := (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 2) z).symm
    change K.homologyπ 2 (HomologicalComplex.cyclesMap m 2 z) =
      HomologicalComplex.homologyMap m 2 (K.homologyπ 2 z) at na
    exact na.trans (((congrArg (HomologicalComplex.homologyMap m 2) hrep).trans deg).trans
      ((congrArg ((d:ℝ) • ·) hrep.symm).trans ((K.homologyπ 2).hom.map_smul _ _).symm))
  obtain ⟨q,hq⟩ := correcting_chain K _ _ same
  refine ⟨d,q,sign,?_⟩
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 2) z
  change K.iCycles 2 (HomologicalComplex.cyclesMap m 2 z) = m.f 2 (K.iCycles 2 z) at h
  rw [hq,h,map_smul,hz]

variable {P Q M : TopCat.{0}}

/-- Sew two given singular three-chains across an arbitrary torus gluing. Their boundary
charts may have different parametrizations. The correction is pushed from the torus itself. -/
theorem sew_along_homeomorphism (p : Tor ⟶ P) (q : Tor ⟶ Q) (a : P ⟶ M) (b : Q ⟶ M)
    (h : Torus ≃ₜ Torus) (glued : p ≫ a = TopCat.ofHom (homeoMap h) ≫ q ≫ b)
    (z : (CS.obj P).X 3) (w : (CS.obj Q).X 3)
    (dz : (CS.obj P).d 3 2 z = -(CS.map p).f 2 squareChain)
    (dw : (CS.obj Q).d 3 2 w = (CS.map q).f 2 squareChain) :
    ∃ d : ℤ, ∃ e : K.X 3, (d=1 ∨ d= -1) ∧
      K.d 3 2 e = (CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain - (d:ℝ) • squareChain ∧
      (CS.obj M).d 3 2 ((CS.map a).f 3 z + (d:ℝ) • (CS.map b).f 3 w +
        (CS.map (q ≫ b)).f 3 e) = 0 := by
  obtain ⟨d,e,sign,he⟩ := homeomorphism_square_chain h
  let F := TopCat.ofHom (homeoMap h)
  let j := q ≫ b
  have oncomp {X Y Z : TopCat.{0}} (r : X ⟶ Y) (s : Y ⟶ Z) (i : ℕ) (c : (CS.obj X).X i) :
      (CS.map (r ≫ s)).f i c = (CS.map s).f i ((CS.map r).f i c) :=
    ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k i) (CS.map_comp r s)) c
  have commute {X Y : TopCat.{0}} (r : X ⟶ Y) (c : (CS.obj X).X 3) :
      (CS.obj Y).d 3 2 ((CS.map r).f 3 c) = (CS.map r).f 2 ((CS.obj X).d 3 2 c) :=
    ConcreteCategory.congr_hom ((CS.map r).comm 3 2) c
  have joined : (CS.map a).f 2 ((CS.map p).f 2 squareChain) =
      (CS.map j).f 2 ((CS.map F).f 2 squareChain) := by
    rw [← oncomp,glued]
    exact oncomp F j 2 squareChain
  refine ⟨d,e,sign,he,?_⟩
  change (CS.obj M).d 3 2 ((CS.map a).f 3 z + (d:ℝ) • (CS.map b).f 3 w + (CS.map j).f 3 e)=0
  rw [map_add,map_add,map_smul,commute,commute,commute,dz,dw,he,map_neg,joined,
    map_sub,map_smul,← oncomp q b]
  abel

end RicciFlow.Geometrization.TorusSeam

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam
namespace RicciFlow.Geometrization.PrescribedRim

private def span {V : ModuleCat ℝ} (v : V) : coeff ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ V v)

private theorem from_one {V : ModuleCat ℝ} (v : V) : (span v) (1:ℝ) = v :=
  LinearMap.toSpanSingleton_apply_one ℝ V v

variable (X : TopCat.{0}) (s : Set X)
private abbrev A := TopCat.of s
private abbrev C := CS.obj X
private abbrev B := CS.obj (A X s)
private abbrev J := relativeChainComplex X s coeff
private abbrev inc := relativeInclusion X s coeff
private abbrev proj := relativeProjection X s coeff

/-- Choose an absolute representative for a relative three-class with exactly
a prescribed boundary cycle in the subspace, not just the same boundary class. -/
theorem prescribe_boundary (u : relativeHomology X s coeff 3) (t : (B X s).cycles 2)
    (bu : relativeConnecting X s coeff 2 u = (B X s).homologyπ 2 t) :
    ∃ w : (C X).X 3, ∃ z : (J X s).cycles 3,
      (J X s).homologyπ 3 z = u ∧ (proj X s).f 3 w = (J X s).iCycles 3 z ∧
      (C X).d 3 2 w = (inc X s).f 2 ((B X s).iCycles 2 t) := by
  let I := inc X s
  let π := proj X s
  let R := J X s
  let B₀ := B X s
  obtain ⟨z,zu⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ 3)).mp inferInstance u
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (π.f 3)).mp
    (inferInstanceAs (Epi ((CategoryTheory.Limits.cokernel.π (inc X s)).f 3))) (R.iCycles 3 z)
  have dc : R.d 3 2 (π.f 3 w) = 0 :=
    (congrArg (R.d 3 2) hw).trans (ConcreteCategory.congr_hom (R.iCycles_d 3 2) z)
  have pc : π.f 2 ((C X).d 3 2 w) = 0 :=
    (ConcreteCategory.congr_hom (π.comm 3 2) w).symm.trans dc
  have image : (C X).d 3 2 w ∈ LinearMap.range (I.f 2).hom := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have h := (ConcreteCategory.congr_hom (relativeProjection_quotientIso X s coeff 2)
      ((C X).d 3 2 w)).symm
    exact h.trans ((congrArg (relativeChainQuotientIso X s coeff 2).hom pc).trans
      (relativeChainQuotientIso X s coeff 2).hom.hom.map_zero)
  obtain ⟨b,hb⟩ := image
  let W := span w
  let β := span b
  have cz : (W ≫ π.f 3) ≫ R.d 3 2 = 0 := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro r
    change R.d 3 2 (π.f 3 (r • w)) = 0
    rw [map_smul,map_smul,dc,smul_zero]
  have cb : β ≫ I.f 2 = W ≫ (C X).d 3 2 := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro r
    change I.f 2 (r • b) = (C X).d 3 2 (r • w)
    rw [map_smul,map_smul]
    exact congrArg (r • ·) hb
  have cb₀ : β ≫ B₀.d 2 1 = 0 := by
    rw [← CategoryTheory.cancel_mono (I.f 1),Category.assoc,← I.comm,reassoc_of% cb,
      HomologicalComplex.d_comp_d,CategoryTheory.Limits.comp_zero,CategoryTheory.Limits.zero_comp]
  let bcy := B₀.liftCycles β 1 (by simp) cb₀ (1:ℝ)
  have ib : B₀.iCycles 2 bcy = b :=
    (ConcreteCategory.congr_hom (B₀.liftCycles_i β 1 (by simp) cb₀) (1:ℝ)).trans (from_one b)
  have zlift : R.liftCycles (W ≫ π.f 3) 2 (by simp) cz (1:ℝ) = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles 3)).mp inferInstance
    exact (ConcreteCategory.congr_hom (R.liftCycles_i (W ≫ π.f 3) 2 (by simp) cz) (1:ℝ)).trans
      ((congrArg (π.f 3) (from_one w)).trans hw)
  have de := (relativeShortExact X s coeff).δ_eq 3 2 (by simp) (W ≫ π.f 3) cz W rfl β cb 1 (by simp)
  have actual : relativeConnecting X s coeff 2 (R.homologyπ 3 (R.liftCycles (W ≫ π.f 3) 2
      (by simp) cz (1:ℝ))) = B₀.homologyπ 2 bcy := ConcreteCategory.congr_hom de (1:ℝ)
  have matchClass : B₀.homologyπ 2 bcy = B₀.homologyπ 2 t := by
    rw [zlift,zu] at actual
    exact actual.symm.trans bu
  obtain ⟨e,he⟩ := correcting_chain B₀ bcy t matchClass
  rw [ib] at he
  have kill : π.f 3 (I.f 3 e) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m 3)
      (relativeInclusion_projection X s coeff)) e
  refine ⟨w-I.f 3 e,z,zu,by rw [map_sub,kill,sub_zero,hw],?_⟩
  rw [map_sub]
  have com : (C X).d 3 2 (I.f 3 e) = I.f 2 (B₀.d 3 2 e) :=
    ConcreteCategory.congr_hom (I.comm 3 2) e
  rw [com,he,map_sub,← hb]
  abel

end RicciFlow.Geometrization.PrescribedRim

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam
open scoped Topology
namespace RicciFlow.Geometrization.CollarDetection

variable (M : TopCat.{0}) (U V : Set M)
abbrev overlap := TopCat.of (U ∩ V : Set M)
abbrev leftIn := subspaceInclusion M (show U ∩ V ⊆ U from Set.inter_subset_left)
abbrev rightIn := subspaceInclusion M (show U ∩ V ⊆ V from Set.inter_subset_right)
abbrev intoM (U : Set M) : TopCat.of U ⟶ M :=
  TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(U,M))

private theorem value_cycle {J : ChainComplex (ModuleCat ℝ) ℕ} (n : ℕ) (z : J.cycles n) :
    (J.sc n).moduleCatCyclesIso.hom z = ⟨J.iCycles n z,
      ConcreteCategory.congr_hom (J.iCycles_d n ((ComplexShape.down ℕ).next n)) z⟩ := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (J.sc n).moduleCatCyclesIso_hom_i z

/-- In an open cover, the native Mayer–Vietoris map of the sum of the two explicit chains
is the class of their common oriented boundary in the overlap. Nonzero there implies
that this particular absolute three-cycle is nonzero in the union. -/
theorem detect_sewn_cycle (hU : IsOpen U) (hV : IsOpen V) (cover : ∀ x : M, x ∈ U ∨ x ∈ V)
    (a : (CS.obj (TopCat.of U)).X 3) (b : (CS.obj (TopCat.of V)).X 3)
    (z : (CS.obj (overlap M U V)).cycles 2)
    (ha : (CS.obj (TopCat.of U)).d 3 2 a =
      (CS.map (leftIn M U V)).f 2 ((CS.obj (overlap M U V)).iCycles 2 z))
    (hb : (CS.obj (TopCat.of V)).d 3 2 b =
      -(CS.map (rightIn M U V)).f 2 ((CS.obj (overlap M U V)).iCycles 2 z))
    (hnz : (CS.obj (overlap M U V)).homologyπ 2 z ≠ 0) :
    ∃ c : (CS.obj M).cycles 3,
      (CS.obj M).iCycles 3 c = (CS.map (intoM M U)).f 3 a + (CS.map (intoM M V)).f 3 b ∧
      singularMayerVietorisConnectingMap coeff M U V hU hV cover 2 ((CS.obj M).homologyπ 3 c) =
        (CS.obj (overlap M U V)).homologyπ 2 z ∧ (CS.obj M).homologyπ 3 c ≠ 0 := by
  let S := subspaceSmallShortComplex M U V coeff
  let m := smallChainMap M (twoSetFamily M U V) coeff
  let i := SSet.chainComplexMap (firstSubspaceToSmall M U V) coeff
  let j := SSet.chainComplexMap (secondSubspaceToSmall M U V) coeff
  let zval := (CS.obj (overlap M U V)).iCycles 2 z
  have agree : i.f 2 ((CS.map (leftIn M U V)).f 2 zval) =
      j.f 2 ((CS.map (rightIn M U V)).f 2 zval) :=
    ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 2)
      (subspaceSmallChainSquare M U V coeff).w) zval
  let cval := i.f 3 a+j.f 3 b
  have closed : S.X₃.d 3 2 cval = 0 := by
    have ca : S.X₃.d 3 2 (i.f 3 a) = i.f 2 ((CS.obj (TopCat.of U)).d 3 2 a) :=
      ConcreteCategory.congr_hom (i.comm 3 2) a
    have cb : S.X₃.d 3 2 (j.f 3 b) = j.f 2 ((CS.obj (TopCat.of V)).d 3 2 b) :=
      ConcreteCategory.congr_hom (j.comm 3 2) b
    change S.X₃.d 3 2 (i.f 3 a+j.f 3 b) = 0
    rw [map_add,ca,cb,ha,hb]
    exact (congrArg (i.f 2 ((CS.map (leftIn M U V)).f 2 zval) + ·) ((j.f 2).hom.map_neg _)).trans
      (by rw [agree,add_neg_cancel])
  let ck : LinearMap.ker (S.X₃.sc 3).g.hom := ⟨cval,by
    change S.X₃.d 3 ((ComplexShape.down ℕ).next 3) cval = 0
    rw [show (ComplexShape.down ℕ).next 3 = 2 by simp]
    exact closed⟩
  let zk : LinearMap.ker (S.X₁.sc 2).g.hom := (S.X₁.sc 2).moduleCatCyclesIso.hom z
  have zz : zk.val = zval := congrArg Subtype.val (value_cycle 2 z)
  have zclass : moduleHomologyClass (S.X₁.sc 2) zk = (CS.obj (overlap M U V)).homologyπ 2 z := by
    change S.X₁.homologyπ 2 ((S.X₁.sc 2).moduleCatCyclesIso.inv ((S.X₁.sc 2).moduleCatCyclesIso.hom z)) = _
    exact congrArg (S.X₁.homologyπ 2) (ConcreteCategory.congr_hom (S.X₁.sc 2).moduleCatCyclesIso.hom_inv_id z)
  let csmall := (S.X₃.sc 3).moduleCatCyclesIso.inv ck
  let c := HomologicalComplex.cyclesMap m 3 csmall
  have hsmall : S.X₃.iCycles 3 csmall = cval :=
    ConcreteCategory.congr_hom (S.X₃.sc 3).moduleCatCyclesIso_inv_iCycles ck
  have image : HomologicalComplex.homologyMap m 3 (moduleHomologyClass (S.X₃.sc 3) ck) =
      (CS.obj M).homologyπ 3 c :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 3) csmall
  have mv := singularMayerVietorisConnectingMap_representative coeff M U V hU hV cover 2 ck a b
    rfl zk (by change (CS.map (leftIn M U V)).f 2 zk.val = _;rw [zz];exact ha.symm)
    (by change -(CS.map (rightIn M U V)).f 2 zk.val = _;rw [zz];exact hb.symm)
  have found : singularMayerVietorisConnectingMap coeff M U V hU hV cover 2 ((CS.obj M).homologyπ 3 c) =
      (CS.obj (overlap M U V)).homologyπ 2 z :=
    ((congrArg (singularMayerVietorisConnectingMap coeff M U V hU hV cover 2) image).symm.trans mv).trans zclass
  refine ⟨c,?_,found,?_⟩
  · let CF := (SSet.chainComplexFunctor (ModuleCat ℝ)).obj coeff
    have one : i ≫ m = CS.map (intoM M U) :=
      (CF.map_comp _ _).symm.trans (congrArg CF.map (firstSubspaceToSmall_ι M U V))
    have two : j ≫ m = CS.map (intoM M V) :=
      (CF.map_comp _ _).symm.trans (congrArg CF.map (secondSubspaceToSmall_ι M U V))
    have cna : (CS.obj M).iCycles 3 c = m.f 3 (S.X₃.iCycles 3 csmall) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 3) csmall
    rw [cna,hsmall]
    change m.f 3 (i.f 3 a+j.f 3 b) = _
    rw [map_add]
    exact congrArg₂ (·+·)
      (ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 3) one) a)
      (ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 3) two) b)
  · intro zero
    exact hnz (found.symm.trans ((congrArg
      (singularMayerVietorisConnectingMap coeff M U V hU hV cover 2) zero).trans
        (singularMayerVietorisConnectingMap coeff M U V hU hV cover 2).hom.map_zero))

end RicciFlow.Geometrization.CollarDetection

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusGluing TorusSeam CollarDetection
open scoped Topology
namespace RicciFlow.Geometrization.MarkedCover

private theorem chain_comp {P Q M : TopCat.{0}} (a : P ⟶ Q) (b : Q ⟶ M) (n : ℕ) (x : (CS.obj P).X n) :
    (CS.map (a ≫ b)).f n x = (CS.map b).f n ((CS.map a).f n x) :=
  ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n) (CS.map_comp a b)) x

private theorem square_image_nonzero {M : TopCat.{0}} (m : Tor ⟶ M) (r : M ⟶ Tor)
    (inv : m ≫ r = 𝟙 Tor) : H₂.map m squareClass ≠ 0 := by
  intro hz
  have h := ConcreteCategory.congr_hom (H₂.map_comp m r).symm squareClass
  have hr : H₂.map r (H₂.map m squareClass) = 0 :=
    (congrArg (H₂.map r) hz).trans (H₂.map r).hom.map_zero
  have hi := congrArg (fun f => H₂.map f squareClass) inv
  have h0 : H₂.map (𝟙 Tor) squareClass = squareClass :=
    ConcreteCategory.congr_hom (H₂.map_id Tor) squareClass
  exact squareClass_ne_zero ((h0.symm.trans hi.symm).trans (h.symm.trans hr))

/-- An actual open cover with a torus retraction detects the sewn cycle. The boundary marking
is allowed to be any homeomorphism. The Mayer–Vietoris image records the exact signed class. -/
theorem arbitrary_gluing_survives (M : TopCat.{0}) (U V : Set M)
    (hU : IsOpen U) (hV : IsOpen V) (cover : ∀ x : M, x ∈ U ∨ x ∈ V)
    (j : Tor ⟶ overlap M U V) (r : overlap M U V ⟶ Tor) (jr : j ≫ r = 𝟙 Tor)
    (h : Torus ≃ₜ Torus) (a : (CS.obj (TopCat.of U)).X 3) (b : (CS.obj (TopCat.of V)).X 3)
    (ha : (CS.obj (TopCat.of U)).d 3 2 a =
      -(CS.map ((TopCat.ofHom (homeoMap h) ≫ j) ≫ leftIn M U V)).f 2 squareChain)
    (hb : (CS.obj (TopCat.of V)).d 3 2 b =
      (CS.map (j ≫ rightIn M U V)).f 2 squareChain) :
    ∃ d : ℤ, ∃ e : K.X 3, ∃ c : (CS.obj M).cycles 3, (d=1 ∨ d= -1) ∧
      K.d 3 2 e = (CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain -
        (d:ℝ) • squareChain ∧
      (CS.obj M).iCycles 3 c = (CS.map (intoM M U)).f 3 a +
        (CS.map (intoM M V)).f 3 ((d:ℝ) • b+(CS.map (j ≫ rightIn M U V)).f 3 e) ∧
      singularMayerVietorisConnectingMap coeff M U V hU hV cover 2 ((CS.obj M).homologyπ 3 c) =
        -(H₂.map (TopCat.ofHom (homeoMap h) ≫ j) squareClass) ∧ (CS.obj M).homologyπ 3 c ≠ 0 := by
  obtain ⟨d,e,sg,he⟩ := homeomorphism_square_chain h
  obtain ⟨z,hz,rep⟩ := squareClass_representative
  let F := TopCat.ofHom (homeoMap h)
  let m := F ≫ j
  let W := CS.obj (overlap M U V)
  let pos := HomologicalComplex.cyclesMap (CS.map m) 2 z
  let neg := -pos
  let g := j ≫ rightIn M U V
  have iz : W.iCycles 2 pos = (CS.map m).f 2 squareChain :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (CS.map m) 2) z).trans
      (congrArg ((CS.map m).f 2) hz)
  have rz : W.iCycles 2 neg = -((CS.map m).f 2 squareChain) := (W.iCycles 2).hom.map_neg pos |>.trans
    (congrArg Neg.neg iz)
  have hv : W.homologyπ 2 pos = H₂.map m squareClass :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (CS.map m) 2) z).symm.trans
      (congrArg (H₂.map m) rep)
  have rv : W.homologyπ 2 neg = -(H₂.map m squareClass) :=
    ((W.homologyπ 2).hom.map_neg pos).trans (congrArg Neg.neg hv)
  let eiso := TopCat.isoOfHomeo (X:=Tor) (Y:=Tor) h
  have back : m ≫ (r ≫ eiso.inv) = 𝟙 Tor := by
    change (eiso.hom ≫ j) ≫ r ≫ eiso.inv = 𝟙 Tor
    rw [Category.assoc,← Category.assoc j,jr,Category.id_comp,Iso.hom_inv_id]
  have nz : W.homologyπ 2 neg ≠ 0 := by
    intro eq
    exact square_image_nonzero m _ back (neg_eq_zero.mp (rv.symm.trans eq))
  have left : (CS.obj (TopCat.of U)).d 3 2 a = (CS.map (leftIn M U V)).f 2 (W.iCycles 2 neg) := by
    rw [rz,map_neg,ha]
    exact congrArg Neg.neg (chain_comp m (leftIn M U V) 2 squareChain)
  have right : (CS.obj (TopCat.of V)).d 3 2 ((d:ℝ) • b+(CS.map g).f 3 e) =
      -(CS.map (rightIn M U V)).f 2 (W.iCycles 2 neg) := by
    have com : (CS.obj (TopCat.of V)).d 3 2 ((CS.map g).f 3 e) = (CS.map g).f 2 (K.d 3 2 e) :=
      ConcreteCategory.congr_hom ((CS.map g).comm 3 2) e
    have lift : (CS.map g).f 2 ((CS.map F).f 2 squareChain) =
        (CS.map (rightIn M U V)).f 2 ((CS.map m).f 2 squareChain) := by
      rw [← chain_comp,← chain_comp]
      exact congrArg (fun k => (CS.map k).f 2 squareChain) (Category.assoc F j _).symm
    rw [map_add,map_smul,hb,com,he,map_sub,map_smul,rz,map_neg,neg_neg]
    change (d:ℝ) • (CS.map g).f 2 squareChain +
      ((CS.map g).f 2 ((CS.map F).f 2 squareChain) -(d:ℝ) • (CS.map g).f 2 squareChain) = _
    rw [lift]
    abel
  obtain ⟨c,chain,detected,nonzero⟩ := detect_sewn_cycle M U V hU hV cover _ _ neg left right nz
  exact ⟨d,e,c,sg,he,chain,detected.trans rv,nonzero⟩

end RicciFlow.Geometrization.MarkedCover

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold
open RicciFlow.Geometrization TorusSquare TorusGluing TorusSeam CollarDetection MarkedCover
open Set
open scoped Topology
namespace RicciFlow.Geometrization.ClosedSeam

variable {M : TopCat.{0}}
def seamIn (e : Tor ⟶ M) (s : Set M) (hs : Set.range e ⊆ s) : Tor ⟶ TopCat.of s :=
  TopCat.ofHom ⟨fun t => ⟨e t,hs ⟨t,rfl⟩⟩,e.hom.continuous.subtype_mk _⟩

private theorem chain_comp {P Q M : TopCat.{0}} (a : P ⟶ Q) (b : Q ⟶ M) (n : ℕ) (x : (CS.obj P).X n) :
    (CS.map (a ≫ b)).f n x = (CS.map b).f n ((CS.map a).f n x) :=
  ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n) (CS.map_comp a b)) x

/-- Thicken a genuine collared cut of a space, detect the explicit sewn class by
Mayer–Vietoris, and read its boundary back in the original torus coordinates. -/
theorem closed_cut_detects_gluing (M : TopCat.{0}) (P Q : Set M) (e : Tor ⟶ M)
    (collar : TwoSidedCollar e) (un : P ∪ Q = univ) (intersection : P ∩ Q = range e)
    (clP : closure (P \ Q) = P) (clQ : closure (Q \ P) = Q)
    (h : Torus ≃ₜ Torus) (z : (CS.obj (TopCat.of P)).X 3) (w : (CS.obj (TopCat.of Q)).X 3)
    (dz : (CS.obj (TopCat.of P)).d 3 2 z =
      -(CS.map (TopCat.ofHom (homeoMap h) ≫
        seamIn e P (intersection.symm.subset.trans inter_subset_left))).f 2 squareChain)
    (dw : (CS.obj (TopCat.of Q)).d 3 2 w =
      (CS.map (seamIn e Q (intersection.symm.subset.trans inter_subset_right))).f 2 squareChain) :
    ∃ (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (cover : ∀ x : M, x ∈ U ∨ x ∈ V)
      (r : overlap M U V ⟶ Tor) (d : ℤ) (k : K.X 3) (c : (CS.obj M).cycles 3),
      (d=1 ∨ d= -1) ∧ K.d 3 2 k = (CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain -
        (d:ℝ) • squareChain ∧
      (CS.obj M).iCycles 3 c = (CS.map (intoM M P)).f 3 z + (d:ℝ) • (CS.map (intoM M Q)).f 3 w +
        (CS.map e).f 3 k ∧
      H₂.map r (singularMayerVietorisConnectingMap coeff M U V hU hV cover 2
        ((CS.obj M).homologyπ 3 c)) = -(H₂.map (TopCat.ofHom (homeoMap h)) squareClass) ∧
      (CS.obj M).homologyπ 3 c ≠ 0 := by
  have pc : IsClosed P := clP ▸ isClosed_closure
  have qc : IsClosed Q := clQ ▸ isClosed_closure
  have pf : frontier P = range e := (frontier_eq_inter_of_closure_sdiff_eq un clP clQ).trans intersection
  have qf : frontier Q = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq ((union_comm _ _).trans un) clQ clP).trans
      ((inter_comm _ _).trans intersection)
  obtain ⟨d,_,_,_,hUV,hI⟩ := collar.exists_open_cover_of_closed_cover un intersection clP clQ
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let C : (Torus×ℝ) ≃ₜ (U ∩ V : Set M) := d.homeomorphRange.trans (Homeomorph.setCongr hI.symm)
  let j : Tor ⟶ overlap M U V := TopCat.ofHom
    ⟨fun p => C (p,0),C.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let r : overlap M U V ⟶ Tor := TopCat.ofHom
    ⟨fun p => (C.symm p).1,continuous_fst.comp C.symm.continuous⟩
  have jr : j ≫ r = 𝟙 Tor := by ext p : 1; exact congrArg Prod.fst (C.symm_apply_apply (p,0))
  let a : TopCat.of P ⟶ TopCat.of U := TopCat.ofHom (d.domainInclusion pc pf.subset)
  let b : TopCat.of Q ⟶ TopCat.of V := TopCat.ofHom (d.reverse.domainInclusion qc qf.subset)
  let p := seamIn e P (intersection.symm.subset.trans inter_subset_left)
  let q := seamIn e Q (intersection.symm.subset.trans inter_subset_right)
  let F := TopCat.ofHom (homeoMap h)
  have pmeet : p ≫ a = j ≫ leftIn M U V := by
    ext t : 1
    apply Subtype.ext
    exact (d.zero_eq t).symm
  have qmeet : q ≫ b = j ≫ rightIn M U V := by
    ext t : 1
    apply Subtype.ext
    exact (d.zero_eq t).symm
  have cov : ∀ x : M, x ∈ U ∨ x ∈ V := by intro x;exact hUV.symm.subset (mem_univ x)
  have da : (CS.obj (TopCat.of U)).d 3 2 ((CS.map a).f 3 z) =
      -(CS.map ((F ≫ j) ≫ leftIn M U V)).f 2 squareChain := by
    have c : (CS.obj (TopCat.of U)).d 3 2 ((CS.map a).f 3 z) =
        (CS.map a).f 2 ((CS.obj (TopCat.of P)).d 3 2 z) := ConcreteCategory.congr_hom ((CS.map a).comm 3 2) z
    rw [c,dz,map_neg,← chain_comp]
    exact congrArg (fun k => -((CS.map k).f 2 squareChain))
      ((Category.assoc F p a).trans ((congrArg (F ≫ ·) pmeet).trans (Category.assoc F j _).symm))
  have db : (CS.obj (TopCat.of V)).d 3 2 ((CS.map b).f 3 w) = (CS.map (j ≫ rightIn M U V)).f 2 squareChain := by
    have c : (CS.obj (TopCat.of V)).d 3 2 ((CS.map b).f 3 w) =
        (CS.map b).f 2 ((CS.obj (TopCat.of Q)).d 3 2 w) := ConcreteCategory.congr_hom ((CS.map b).comm 3 2) w
    rw [c,dw,← chain_comp]
    exact congrArg (fun k => (CS.map k).f 2 squareChain) qmeet
  let ou := d.isOpen_domainNeighborhood P
  let ov := d.reverse.isOpen_domainNeighborhood Q
  obtain ⟨s,k,c,sign,dk,ic,mv,nz⟩ := arbitrary_gluing_survives M U V ou ov cov j r jr h
    ((CS.map a).f 3 z) ((CS.map b).f 3 w) da db
  have intoP : a ≫ intoM M U = intoM M P := by ext t : 1; rfl
  have intoQ : b ≫ intoM M V = intoM M Q := by ext t : 1; rfl
  have intoE : (j ≫ rightIn M U V) ≫ intoM M V = e := by ext t : 1;exact d.zero_eq t
  have back : (F ≫ j) ≫ r = F := by rw [Category.assoc,jr,Category.comp_id]
  refine ⟨U,V,ou,ov,cov,r,s,k,c,sign,dk,?_,?_,nz⟩
  · rw [ic,map_add,map_smul,← chain_comp,← chain_comp,← chain_comp,intoP,intoQ,intoE,add_assoc]
  · have sm := (ConcreteCategory.congr_hom (H₂.map_comp (F ≫ j) r) squareClass).symm
    exact ((congrArg (H₂.map r) mv).trans ((H₂.map r).hom.map_neg _)).trans
      (congrArg Neg.neg (sm.trans (congrArg (fun k => H₂.map k squareClass) back)))

end RicciFlow.Geometrization.ClosedSeam

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold
open RicciFlow.Geometrization TorusSquare ProductFiber MixedPrimeTorus TorusGluing TorusSeam
open RadialProduct ProductRelativeClass PrescribedRim CollarDetection ClosedSeam
open Set
namespace RicciFlow.Geometrization.MixedSeamClass

/-- The boundary square with its genuine marked image in the other compact cut piece. -/
abbrev markedBoundary {Q : TopCat.{0}} (q : Tor ⟶ Q) : Set Q := range q
def chartImage {Q : TopCat.{0}} (q : Tor ⟶ Q) : Tor ⟶ TopCat.of (markedBoundary q) :=
  TopCat.ofHom ⟨fun p => ⟨q p,⟨p,rfl⟩⟩,q.hom.continuous.subtype_mk _⟩

/-- A relative orientation class with the specified torus boundary can be lifted to a chain
whose exact boundary is the marked two-triangle square. It represents the same input class. -/
theorem other_side_chain (Q : TopCat.{0}) (q : Tor ⟶ Q)
    (b : relativeHomology Q (markedBoundary q) coeff 3)
    (orientation : relativeConnecting Q (markedBoundary q) coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass) :
    ∃ w : (TorusSeam.CS.obj Q).X 3, ∃ t : (relativeChainComplex Q (markedBoundary q) coeff).cycles 3,
      (relativeChainComplex Q (markedBoundary q) coeff).homologyπ 3 t = b ∧
      (relativeProjection Q (markedBoundary q) coeff).f 3 w =
        (relativeChainComplex Q (markedBoundary q) coeff).iCycles 3 t ∧
      (TorusSeam.CS.obj Q).d 3 2 w = (TorusSeam.CS.map q).f 2 squareChain := by
  let e := chartImage q
  let m := TorusSeam.CS.map e
  obtain ⟨z,hz,rep⟩ := squareClass_representative
  let r := HomologicalComplex.cyclesMap m 2 z
  let J := TorusSeam.CS.obj (TopCat.of (markedBoundary q))
  have iz : J.iCycles 2 r = m.f 2 squareChain :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 2) z).trans (congrArg (m.f 2) hz)
  have hr : J.homologyπ 2 r = TorusSeam.H₂.map e squareClass :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 2) z).symm.trans
      (congrArg (TorusSeam.H₂.map e) rep)
  obtain ⟨w,t,ht,hp,dw⟩ := prescribe_boundary Q (markedBoundary q) b r (orientation.trans hr.symm)
  let i := intoM Q (markedBoundary q)
  have ident : e ≫ i = q := by ext x : 1; rfl
  have functor := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 2)
    (TorusSeam.CS.map_comp e i).symm) squareChain
  refine ⟨w,t,ht,hp,dw.trans ?_⟩
  rw [iz]
  exact functor.trans (congrArg (fun k => (TorusSeam.CS.map k).f 2 squareChain) ident)

/-- For the specific punctured product and its rim, compute the chain, relative boundary,
nonzero class, degree two and zero norm at the same time. -/
theorem chosen_product_representative :
    ∃ u : SimplicialVolume.homology (TopCat.of P) productRim 3, ∃ z : (TorusSeam.CS.obj (TopCat.of P)).X 3,
      (∃ t : (relativeChainComplex (TopCat.of P) productRim coeff).cycles 3,
        (relativeChainComplex (TopCat.of P) productRim coeff).homologyπ 3 t = u ∧
        (relativeProjection (TopCat.of P) productRim coeff).f 3 z =
          (relativeChainComplex (TopCat.of P) productRim coeff).iCycles 3 t) ∧
      relativeConnecting (TopCat.of P) productRim coeff 2 u = -orientedRim ∧ u ≠ 0 ∧
      relativeHomologyMap coeff (TopCat.ofHom (fiberSquare (F:=Fsquare)))
        (square_preserves_rim squareRim) 3 u = (2:ℝ) • u ∧ SimplicialVolume.relativeNorm u = 0 ∧
      (TorusSeam.CS.obj (TopCat.of P)).d 3 2 z = -((TorusSeam.CS.map (TopCat.ofHom (rimTorus squareRim))).f 2 squareChain) := by
  obtain ⟨u,du,nz,deg,norm⟩ := product_cycle_degree_two
  let turn := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  let E := ((squareRim_is_boundary.1.isEmbedding.comp turn.isEmbedding).prodMap turn.isEmbedding).toHomeomorph
  let e := (TopCat.isoOfHomeo (X:=Tor) (Y:=TopCat.of productRim) E).hom
  let J := TorusSeam.CS.obj (TopCat.of productRim)
  let i := intoM (TopCat.of P) productRim
  have comp : e ≫ i = TopCat.ofHom (rimTorus squareRim) := by ext t : 1; rfl
  obtain ⟨t,ht,rep⟩ := squareClass_representative
  let pos := HomologicalComplex.cyclesMap (TorusSeam.CS.map e) 2 t
  have ip : J.iCycles 2 pos = (TorusSeam.CS.map e).f 2 squareChain :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (TorusSeam.CS.map e) 2) t).trans
      (congrArg ((TorusSeam.CS.map e).f 2) ht)
  have hp : J.homologyπ 2 pos = orientedRim :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (TorusSeam.CS.map e) 2) t).symm.trans
      (congrArg (TorusSeam.H₂.map e) rep)
  have db : relativeConnecting (TopCat.of P) productRim coeff 2 u = J.homologyπ 2 (-pos) :=
    du.trans ((congrArg Neg.neg hp.symm).trans ((J.homologyπ 2).hom.map_neg pos).symm)
  obtain ⟨w,v,hv,hq,dw⟩ := prescribe_boundary (TopCat.of P) productRim u (-pos) db
  refine ⟨u,w,⟨v,hv,hq⟩,du,nz,deg,norm,dw.trans ?_⟩
  have functor := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 2)
    (TorusSeam.CS.map_comp e i).symm) squareChain
  exact ((congrArg ((TorusSeam.CS.map i).f 2) (((J.iCycles 2).hom.map_neg pos).trans (congrArg Neg.neg ip))).trans
    (((TorusSeam.CS.map i).f 2).hom.map_neg _)).trans (congrArg Neg.neg (functor.trans
      (congrArg (fun k => (TorusSeam.CS.map k).f 2 squareChain) comp)))

/-- The mixed-prime product contributes its actual degree-two, norm-zero class. Across its
genuine separating torus, the chain sewn to any oriented second piece is detected in the
ambient three-homology. Only the second side supplies its relative orientation class. -/
theorem mixed_gluing_detected (M : TopCat.{0}) (P₀ Q : Set M) (e : Tor ⟶ M)
    (collar : TwoSidedCollar e) (un : P₀ ∪ Q = univ) (meet : P₀ ∩ Q = range e)
    (clP : closure (P₀ \ Q) = P₀) (clQ : closure (Q \ P₀) = Q)
    (side : P ≃ₜ P₀) (h : Torus ≃ₜ Torus)
    (marking : TopCat.ofHom (rimTorus squareRim) ≫
      (TopCat.isoOfHomeo (X:=TopCat.of P) (Y:=TopCat.of P₀) side).hom =
      TopCat.ofHom (homeoMap h) ≫ seamIn e P₀ (meet.symm.subset.trans inter_subset_left))
    (b : relativeHomology (TopCat.of Q)
      (markedBoundary (seamIn e Q (meet.symm.subset.trans inter_subset_right))) coeff 3)
    (qb : relativeConnecting (TopCat.of Q)
      (markedBoundary (seamIn e Q (meet.symm.subset.trans inter_subset_right))) coeff 2 b =
      TorusSeam.H₂.map (chartImage (seamIn e Q (meet.symm.subset.trans inter_subset_right))) squareClass) :
    ∃ (u : SimplicialVolume.homology (TopCat.of P) productRim 3)
      (z : (TorusSeam.CS.obj (TopCat.of P)).X 3) (w : (TorusSeam.CS.obj (TopCat.of Q)).X 3)
      (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (cover : ∀ x : M, x ∈ U ∨ x ∈ V)
      (r : overlap M U V ⟶ Tor) (d : ℤ) (k : K.X 3) (c : (TorusSeam.CS.obj M).cycles 3),
      u ≠ 0 ∧ SimplicialVolume.relativeNorm u = 0 ∧
      (∃ t : (relativeChainComplex (TopCat.of P) productRim coeff).cycles 3,
        (relativeChainComplex (TopCat.of P) productRim coeff).homologyπ 3 t = u ∧
        (relativeProjection (TopCat.of P) productRim coeff).f 3 z =
          (relativeChainComplex (TopCat.of P) productRim coeff).iCycles 3 t) ∧
      (∃ t : (relativeChainComplex (TopCat.of Q)
          (markedBoundary (seamIn e Q (meet.symm.subset.trans inter_subset_right))) coeff).cycles 3,
        (relativeChainComplex (TopCat.of Q) _ coeff).homologyπ 3 t = b ∧
        (relativeProjection (TopCat.of Q) _ coeff).f 3 w =
          (relativeChainComplex (TopCat.of Q) _ coeff).iCycles 3 t) ∧
      (d=1 ∨ d= -1) ∧ K.d 3 2 k = (TorusSeam.CS.map (TopCat.ofHom (homeoMap h))).f 2 squareChain -(d:ℝ) • squareChain ∧
      (TorusSeam.CS.obj M).iCycles 3 c = (TorusSeam.CS.map ((TopCat.isoOfHomeo (X:=TopCat.of P) (Y:=TopCat.of P₀) side).hom
        ≫ intoM M P₀)).f 3 z + (d:ℝ) • (TorusSeam.CS.map (intoM M Q)).f 3 w + (TorusSeam.CS.map e).f 3 k ∧
      TorusSeam.H₂.map r (singularMayerVietorisConnectingMap coeff M U V hU hV cover 2
        ((TorusSeam.CS.obj M).homologyπ 3 c)) = -(TorusSeam.H₂.map (TopCat.ofHom (homeoMap h)) squareClass) ∧
      (TorusSeam.CS.obj M).homologyπ 3 c ≠ 0 := by
  obtain ⟨u,z,zrep,_,nz,_,norm,dz⟩ := chosen_product_representative
  let q := seamIn e Q (meet.symm.subset.trans inter_subset_right)
  obtain ⟨w,t,ht,hw,dw⟩ := other_side_chain (TopCat.of Q) q b qb
  let a := (TopCat.isoOfHomeo (X:=TopCat.of P) (Y:=TopCat.of P₀) side).hom
  let p := TopCat.ofHom (rimTorus squareRim)
  have dz' : (TorusSeam.CS.obj (TopCat.of P₀)).d 3 2 ((TorusSeam.CS.map a).f 3 z) =
      -(TorusSeam.CS.map (TopCat.ofHom (homeoMap h) ≫ seamIn e P₀ (meet.symm.subset.trans inter_subset_left))).f 2 squareChain := by
    have com := ConcreteCategory.congr_hom ((TorusSeam.CS.map a).comm 3 2) z
    change (TorusSeam.CS.obj (TopCat.of P₀)).d 3 2 ((TorusSeam.CS.map a).f 3 z) =
      (TorusSeam.CS.map a).f 2 ((TorusSeam.CS.obj (TopCat.of P)).d 3 2 z) at com
    rw [com,dz,map_neg]
    have functor := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 2)
      (TorusSeam.CS.map_comp p a).symm) squareChain
    exact congrArg Neg.neg (functor.trans (congrArg (fun k => (TorusSeam.CS.map k).f 2 squareChain) marking))
  obtain ⟨U,V,hU,hV,cv,r,d,k,c,sign,ker,chain,mv,nonzero⟩ :=
    closed_cut_detects_gluing M P₀ Q e collar un meet clP clQ h ((TorusSeam.CS.map a).f 3 z) w dz' dw
  refine ⟨u,z,w,U,V,hU,hV,cv,r,d,k,c,nz,norm,zrep,⟨t,ht,hw⟩,sign,ker,chain.trans ?_,mv,nonzero⟩
  have functor := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 3)
    (TorusSeam.CS.map_comp a (intoM M P₀)).symm) z
  exact congrArg (fun x => x + (d:ℝ) • (TorusSeam.CS.map (intoM M Q)).f 3 w + (TorusSeam.CS.map e).f 3 k) functor

end RicciFlow.Geometrization.MixedSeamClass

end

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam SimplicialVolume
namespace RicciFlow.Geometrization.SeamIteration

variable {X Y : TopCat.{0}} {m n : ℕ}

/-- The normalized action on chains after j applications, written as a linear map. -/
def normalized (f : X ⟶ X) (n : ℕ) : ℕ → (CS.obj X).X n →ₗ[ℝ] (CS.obj X).X n
  | 0 => LinearMap.id
  | j+1 => (1/2:ℝ) • (((CS.map f).f n).hom.comp (normalized f n j))

theorem normalized_succ (f : X ⟶ X) (j : ℕ) (z : (CS.obj X).X n) :
    normalized f n (j+1) z = (1/2:ℝ) • ((CS.map f).f n (normalized f n j z)) := rfl

theorem evaluation (f : X ⟶ X) (c : expression X n) (j : ℕ) :
    chain (halfCover f c j) = normalized f n j (chain c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (halfCover_chain_succ f c j).trans (congrArg (fun v => (1/2:ℝ) • ((CS.map f).f n v)) ih)

private theorem normalized_commute (f : X ⟶ X) (g : Y ⟶ Y)
    (L : (CS.obj X).X n →ₗ[ℝ] (CS.obj Y).X m)
    (com : ∀ v, L ((CS.map f).f n v) = (CS.map g).f m (L v)) (j : ℕ) (x : (CS.obj X).X n) :
    L (normalized f n j x) = normalized g m j (L x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [normalized_succ,normalized_succ,L.map_smul,com,ih]

theorem normalized_boundary (f : X ⟶ X) (j : ℕ) (z : (CS.obj X).X n) :
    (CS.obj X).d n m (normalized f n j z) = normalized f m j ((CS.obj X).d n m z) :=
  normalized_commute f f ((CS.obj X).d n m).hom (fun v => ConcreteCategory.congr_hom ((CS.map f).comm n m) v) j z

theorem normalized_map (f : X ⟶ X) (g : Y ⟶ Y) (p : X ⟶ Y) (hp : f ≫ p = p ≫ g)
    (j : ℕ) (z : (CS.obj X).X n) :
    (CS.map p).f n (normalized f n j z) = normalized g n j ((CS.map p).f n z) := by
  apply normalized_commute
  intro v
  have he := ((CS.map_comp f p).symm.trans (congrArg CS.map hp)).trans (CS.map_comp p g)
  exact ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n) he) v

/-- Record both an actual cycle chain and the class it represents in absolute homology. -/
def AbsoluteRep (z : (CS.obj X).X n) (α : (CS.obj X).homology n) : Prop :=
  ∃ v : (CS.obj X).cycles n, (CS.obj X).iCycles n v = z ∧ (CS.obj X).homologyπ n v = α

theorem normalized_rep (f : X ⟶ X) (α : (CS.obj X).homology n)
    (doubles : HomologicalComplex.homologyMap (CS.map f) n α = (2:ℝ) • α)
    (x : (CS.obj X).X n) (hx : AbsoluteRep x α) (j : ℕ) : AbsoluteRep (normalized f n j x) α := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    obtain ⟨v,hv,rc⟩ := ih
    let t := HomologicalComplex.cyclesMap (CS.map f) n v
    have iv : (CS.obj X).iCycles n t = (CS.map f).f n (normalized f n j x) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (CS.map f) n) v).trans
        (congrArg ((CS.map f).f n) hv)
    have rep : (CS.obj X).homologyπ n t = (2:ℝ) • α :=
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (CS.map f) n) v).symm.trans
        ((congrArg (HomologicalComplex.homologyMap (CS.map f) n) rc).trans doubles)
    refine ⟨(1/2:ℝ) • t,(((CS.obj X).iCycles n).hom.map_smul _ _).trans (congrArg ((1/2:ℝ) • ·) iv),?_⟩
    exact (((CS.obj X).homologyπ n).hom.map_smul _ _).trans ((congrArg ((1/2:ℝ) • ·) rep).trans (by
      rw [smul_smul];norm_num))

end RicciFlow.Geometrization.SeamIteration

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam TorusGluing SeamIteration
namespace RicciFlow.Geometrization.SeamDilution

abbrev D := TopCat.ofHom doubleFiber
abbrev E (h : Torus ≃ₜ Torus) := TopCat.isoOfHomeo (X:=Tor) (Y:=Tor) h
abbrev along (h : Torus ≃ₜ Torus) := (E h).inv ≫ D ≫ (E h).hom
abbrev fP := TopCat.ofHom (ProductFiber.fiberSquare (F:=ProductFiber.Fsquare))
abbrev p := TopCat.ofHom (ProductFiber.rimTorus MixedPrimeTorus.squareRim)
abbrev preserve := ProductFiber.square_preserves_rim MixedPrimeTorus.squareRim

def listSquare : SimplicialVolume.expression Tor 2 :=
  [(1,TorusSquare.simplex ![(0,0),(1,0),(1,1)]),(-1,TorusSquare.simplex ![(0,0),(0,1),(1,1)])]

theorem square_value : SimplicialVolume.chain listSquare = squareChain := by
  change (1:ℝ) • polygon ![(0,0),(1,0),(1,1)] + ((-1:ℝ) • polygon ![(0,0),(0,1),(1,1)] + 0) = _
  rw [squareChain,sub_eq_add_neg,one_smul,neg_one_smul,add_zero]
  rfl

theorem square_mass : SimplicialVolume.mass listSquare = 2 := by
  norm_num [SimplicialVolume.mass,listSquare]

theorem commute_mark (h : Torus ≃ₜ Torus) : D ≫ (E h).hom = (E h).hom ≫ along h := by
  change D ≫ (E h).hom = (E h).hom ≫ (E h).inv ≫ D ≫ (E h).hom
  rw [← Category.assoc (E h).hom,(E h).hom_inv_id,Category.id_comp]

theorem commute_rim : D ≫ p = p ≫ fP := by
  ext t : 1
  apply Prod.ext
  · rfl
  · change (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0) (t.2+t.2)) =
      (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0) t.2)^2
    simp only [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,pow_two]

private theorem hom_comp {X Y Z : TopCat.{0}} (u : X ⟶ Y) (v : Y ⟶ Z) (x : H₂.obj X) :
    H₂.map (u ≫ v) x = H₂.map v (H₂.map u x) :=
  ConcreteCategory.congr_hom (H₂.map_comp u v) x

/-- Conjugating the fiber covering by an arbitrary torus homeomorphism still doubles the
particular marked square class. The two covering maps commute with the seam marking exactly. -/
theorem conjugate_doubles (h : Torus ≃ₜ Torus) : H₂.map (along h) squareClass = (2:ℝ) • squareClass := by
  obtain ⟨a,b,_,_,sg⟩ := homeomorphism_square_orientation h.symm
  let d : ℝ := ((a.1*b.2-a.2*b.1:ℤ):ℝ)
  have inv : H₂.map (E h).inv squareClass = d • squareClass := sg
  have id : H₂.map (E h).hom (H₂.map (E h).inv squareClass) = squareClass :=
    (hom_comp (E h).inv (E h).hom squareClass).symm.trans
      ((congrArg (fun l => H₂.map l squareClass) (E h).inv_hom_id).trans
        (ConcreteCategory.congr_hom (H₂.map_id Tor) squareClass))
  have twice : H₂.map D (H₂.map (E h).inv squareClass) = (2:ℝ) • H₂.map (E h).inv squareClass := by
    rw [inv]
    exact ((H₂.map D).hom.map_smul d squareClass).trans
      ((congrArg (d • ·) doubleFiber_square).trans (smul_comm d (2:ℝ) squareClass))
  exact (hom_comp (E h).inv (D ≫ (E h).hom) _).trans
    ((hom_comp D (E h).hom _).trans ((congrArg (H₂.map (E h).hom) twice).trans
      (((H₂.map (E h).hom).hom.map_smul _ _).trans (congrArg ((2:ℝ) • ·) id))))

abbrev expressionAt {X : TopCat.{0}} (f : X ⟶ X) {n : ℕ}
    (s : SimplicialVolume.expression X n) (j : ℕ) := SimplicialVolume.halfCover f s j
abbrev valueAt {X : TopCat.{0}} (f : X ⟶ X) {n : ℕ}
    (s : SimplicialVolume.expression X n) (j : ℕ) := SimplicialVolume.chain (expressionAt f s j)
abbrev massAt {X : TopCat.{0}} (f : X ⟶ X) {n : ℕ}
    (s : SimplicialVolume.expression X n) (j : ℕ) := SimplicialVolume.mass (expressionAt f s j)

theorem evolving_square (g : Tor ⟶ Tor) (degree : H₂.map g squareClass = (2:ℝ) • squareClass) (j : ℕ) :
    AbsoluteRep (valueAt g listSquare j) squareClass ∧ massAt g listSquare j = 2/(2:ℝ)^j := by
  have h := evaluation g listSquare j
  rw [square_value] at h
  refine ⟨?_,?_⟩
  · change AbsoluteRep (SimplicialVolume.chain (SimplicialVolume.halfCover g listSquare j)) squareClass
    rw [h]
    exact normalized_rep g squareClass degree squareChain squareClass_representative j
  · exact (SimplicialVolume.halfCover_mass g listSquare j).trans (congrArg (·/(2:ℝ)^j) square_mass)

/-- All three torus lists have small coefficient sums on the same iterate. The two outgoing
squares stay in their own positive marked classes and the actual torus chain corrects them. -/
theorem dilute_seam (h : Torus ≃ₜ Torus) :
    ∃ (d : ℤ) (k : SimplicialVolume.expression Tor 3), (d=1 ∨ d= -1) ∧
      ∀ j : ℕ, AbsoluteRep (valueAt D listSquare j) squareClass ∧
        AbsoluteRep (valueAt (along h) listSquare j) squareClass ∧
        K.d 3 2 (valueAt (along h) k j) =
          (CS.map (E h).hom).f 2 (valueAt D listSquare j) - (d:ℝ) • valueAt (along h) listSquare j ∧
        massAt D listSquare j = 2/(2:ℝ)^j ∧ massAt (along h) listSquare j = 2/(2:ℝ)^j ∧
        massAt (along h) k j = SimplicialVolume.mass k / (2:ℝ)^j := by
  obtain ⟨d,k,sign,dk⟩ := homeomorphism_square_chain h
  obtain ⟨v,hv⟩ := SimplicialVolume.expression_of_chain (X:=Tor) k
  refine ⟨d,v,sign,fun j => ?_⟩
  have left := evolving_square D doubleFiber_square j
  have right := evolving_square (along h) (conjugate_doubles h) j
  refine ⟨left.1,right.1,?_,left.2,right.2,SimplicialVolume.halfCover_mass _ _ _⟩
  have ev := evaluation (along h) v j
  rw [hv] at ev
  have es := (evaluation D listSquare j).trans (congrArg (normalized D 2 j) square_value)
  have et := (evaluation (along h) listSquare j).trans (congrArg (normalized (along h) 2 j) square_value)
  change K.d 3 2 (SimplicialVolume.chain (expressionAt (along h) v j)) = _
  rw [ev]
  have bd : K.d 3 2 (normalized (along h) 3 j k) = normalized (along h) 2 j (K.d 3 2 k) :=
    normalized_boundary _ _ _
  have nat := normalized_map D (along h) (E h).hom (commute_mark h) j squareChain
  change K.d 3 2 k = (CS.map (E h).hom).f 2 squareChain - (d:ℝ) • squareChain at dk
  rw [bd,dk,map_sub,map_smul,← nat,← es,← et]

end RicciFlow.Geometrization.SeamDilution

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam SeamIteration SeamDilution MixedSeamClass
open ProductFiber RadialProduct Set
namespace RicciFlow.Geometrization.ProductDilution

/-- One chosen product class has explicit representatives whose masses tend to zero, while
their exact boundary is the marked, normalized fiber-doubling image at every stage. -/
theorem product_side_dilution :
    ∃ (u : SimplicialVolume.homology (TopCat.of P) productRim 3)
      (z : SimplicialVolume.expression (TopCat.of P) 3), u ≠ 0 ∧
      relativeConnecting (TopCat.of P) productRim TorusSquare.coeff 2 u = -orientedRim ∧
      ∀ j : ℕ, SimplicialVolume.Represents (expressionAt fP z j) u ∧
        (TorusSeam.CS.obj (TopCat.of P)).d 3 2 (valueAt fP z j) =
          -((TorusSeam.CS.map p).f 2 (valueAt D listSquare j)) ∧
        massAt fP z j = SimplicialVolume.mass z/(2:ℝ)^j := by
  obtain ⟨u,z,⟨t,hu,rep⟩,db,nz,deg,_,dz⟩ := chosen_product_representative
  obtain ⟨v,hv⟩ := SimplicialVolume.expression_of_chain (X:=TopCat.of P) z
  have hrep : SimplicialVolume.Represents v u := ⟨t,(congrArg
    ((relativeProjection (TopCat.of P) productRim TorusSquare.coeff).f 3) hv).trans rep,hu⟩
  refine ⟨u,v,nz,db,fun j => ⟨SimplicialVolume.halfCover_chosen fP preserve u deg hrep j,?_,
    SimplicialVolume.halfCover_mass _ _ _⟩⟩
  have zval := (evaluation fP v j).trans (congrArg (normalized fP 3 j) hv)
  have sval := (evaluation D listSquare j).trans (congrArg (normalized D 2 j) square_value)
  have nat := normalized_map D fP p commute_rim j squareChain
  have bd : (TorusSeam.CS.obj (TopCat.of P)).d 3 2 (normalized fP 3 j z) =
      normalized fP 2 j ((TorusSeam.CS.obj (TopCat.of P)).d 3 2 z) := normalized_boundary _ _ _
  change (TorusSeam.CS.obj (TopCat.of P)).d 3 2 (SimplicialVolume.chain (expressionAt fP v j)) = _
  rw [zval,bd,dz,map_neg,← nat,← sval]

/-- The other piece can always realize the prescribed normalized boundary by an actual chain
representing the same input class. This result makes no estimate on the mass of that chain. -/
theorem second_side_with_boundary (Q : TopCat.{0}) (q : Tor ⟶ Q)
    (b : relativeHomology Q (markedBoundary q) TorusSquare.coeff 3)
    (orientation : relativeConnecting Q (markedBoundary q) TorusSquare.coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass)
    (s : K.X 2) (hs : AbsoluteRep s squareClass) :
    ∃ w : SimplicialVolume.expression Q 3, SimplicialVolume.Represents w b ∧
      (TorusSeam.CS.obj Q).d 3 2 (SimplicialVolume.chain w) = (TorusSeam.CS.map q).f 2 s := by
  let e := chartImage q
  let m := TorusSeam.CS.map e
  obtain ⟨z,hz,rep⟩ := hs
  let r := HomologicalComplex.cyclesMap m 2 z
  let J := TorusSeam.CS.obj (TopCat.of (markedBoundary q))
  have iz : J.iCycles 2 r = m.f 2 s :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 2) z).trans (congrArg (m.f 2) hz)
  have hr : J.homologyπ 2 r = TorusSeam.H₂.map e squareClass :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 2) z).symm.trans
      (congrArg (TorusSeam.H₂.map e) rep)
  obtain ⟨w,t,ht,hp,dw⟩ := PrescribedRim.prescribe_boundary Q (markedBoundary q) b r
    (orientation.trans hr.symm)
  let i := CollarDetection.intoM Q (markedBoundary q)
  have ident : e ≫ i = q := by ext x : 1; rfl
  have functor := ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k 2)
    (TorusSeam.CS.map_comp e i).symm) s
  obtain ⟨v,hv⟩ := SimplicialVolume.expression_of_chain (X:=Q) w
  refine ⟨v,⟨t,(congrArg ((relativeProjection Q (markedBoundary q) TorusSquare.coeff).f 3) hv).trans hp,ht⟩,?_⟩
  rw [hv,dw,iz]
  exact functor.trans (congrArg (fun k => (TorusSeam.CS.map k).f 2 s) ident)

end RicciFlow.Geometrization.ProductDilution

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam SeamIteration SeamDilution ProductDilution MixedSeamClass
open ProductFiber RadialProduct Set
namespace RicciFlow.Geometrization.CompatibleMass

set_option maxHeartbeats 2000000 in
/-- All named chains are finite coefficient lists, with their original classes and their
actual oriented boundary equations recorded before the pieces are included in a manifold. -/
structure Lists (h : Torus ≃ₜ Torus) (Q : TopCat.{0}) (q : Tor ⟶ Q)
    (u : SimplicialVolume.homology (TopCat.of P) productRim 3)
    (b : relativeHomology Q (markedBoundary q) TorusSquare.coeff 3) (d : ℤ) where
  productChain : SimplicialVolume.expression (TopCat.of P) 3
  secondChain : SimplicialVolume.expression Q 3
  firstSquare : SimplicialVolume.expression Tor 2
  secondSquare : SimplicialVolume.expression Tor 2
  correction : SimplicialVolume.expression Tor 3
  product_rep : SimplicialVolume.Represents productChain u
  second_rep : SimplicialVolume.Represents secondChain b
  first_mark : AbsoluteRep (SimplicialVolume.chain firstSquare) squareClass
  second_mark : AbsoluteRep (SimplicialVolume.chain secondSquare) squareClass
  product_boundary : (TorusSeam.CS.obj (TopCat.of P)).d 3 2 (SimplicialVolume.chain productChain) =
    -(TorusSeam.CS.map p).f 2 (SimplicialVolume.chain firstSquare)
  second_boundary : (TorusSeam.CS.obj Q).d 3 2 (SimplicialVolume.chain secondChain) =
    (TorusSeam.CS.map q).f 2 (SimplicialVolume.chain secondSquare)
  correction_boundary : (TorusSeam.CS.obj Tor).d 3 2 (SimplicialVolume.chain correction) =
    (TorusSeam.CS.map (E h).hom).f 2 (SimplicialVolume.chain firstSquare) -
      (d:ℝ) • SimplicialVolume.chain secondSquare

/-- Total mass of the four finite lists controlled by the annular gluing construction. -/
def controlled {h : Torus ≃ₜ Torus} {Q : TopCat.{0}} {q : Tor ⟶ Q}
    {u : SimplicialVolume.homology (TopCat.of P) productRim 3}
    {b : relativeHomology Q (markedBoundary q) TorusSquare.coeff 3} {d : ℤ}
    (c : Lists h Q q u b d) : ℝ :=
  SimplicialVolume.mass c.productChain + SimplicialVolume.mass c.firstSquare +
    SimplicialVolume.mass c.secondSquare + SimplicialVolume.mass c.correction

/-- For every torus gluing and every positive tolerance, a single iteration gives actual
compatible representatives. The entire product side, both marked squares and the correcting
chain together have smaller mass. The second side realizes its class and its prescribed boundary. -/
theorem arbitrarily_small_matching (h : Torus ≃ₜ Torus) (Q : TopCat.{0}) (q : Tor ⟶ Q)
    (b : relativeHomology Q (markedBoundary q) TorusSquare.coeff 3)
    (orientation : relativeConnecting Q (markedBoundary q) TorusSquare.coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass) :
    ∃ (u : SimplicialVolume.homology (TopCat.of P) productRim 3) (d : ℤ),
      u ≠ 0 ∧ relativeConnecting (TopCat.of P) productRim TorusSquare.coeff 2 u = -orientedRim ∧
      (d=1 ∨ d= -1) ∧ ∀ η : ℝ, 0 < η → ∃ chains : Lists h Q q u b d, controlled chains < η := by
  obtain ⟨u,z,nz,du,product⟩ := product_side_dilution
  obtain ⟨d,k,sg,seam⟩ := dilute_seam h
  refine ⟨u,d,nz,du,sg,fun η positive => ?_⟩
  let cap := SimplicialVolume.mass z + 2 + 2 + SimplicialVolume.mass k
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (cap/η) (by norm_num : (1:ℝ)<2)
  obtain ⟨pr,pb,pm⟩ := product j
  obtain ⟨la,ra,cm,lm,rm,km⟩ := seam j
  obtain ⟨w,wr,wb⟩ := second_side_with_boundary Q q b orientation _ ra
  let chosen : Lists h Q q u b d :=
    ⟨expressionAt fP z j,w,expressionAt D listSquare j,expressionAt (along h) listSquare j,
      expressionAt (along h) k j,pr,wr,la,ra,pb,wb,cm⟩
  refine ⟨chosen,?_⟩
  change massAt fP z j + massAt D listSquare j + massAt (along h) listSquare j + massAt (along h) k j < η
  rw [pm,lm,rm,km,← add_div,← add_div,← add_div]
  exact (div_lt_iff₀ (pow_pos (by norm_num) _)).mpr
    ((div_lt_iff₀ positive).mp hj |>.trans_eq (mul_comm _ _))

/-- A shear marking sends the outgoing fiber to the slope (1,1). -/
def shear : Torus ≃ₜ Torus where
  toFun t := (t.1+t.2,t.2)
  invFun t := (t.1-t.2,t.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

/-- In the new coordinates conjugated doubling is (x+y,2y). Applying the old
diagonal formula in both charts fails on every point with nonzero second coordinate. -/
theorem shear_changes_doubling (t : Torus) :
    along shear t = (t.1+t.2,t.2+t.2) ∧
      (t.2 ≠ 0 → shear (doubleFiber t) ≠ doubleFiber (shear t)) := by
  constructor
  · apply Prod.ext
    · change (t.1-t.2)+(t.2+t.2) = t.1+t.2
      abel
    · rfl
  · intro nz eq
    have wrong := congrArg Prod.fst eq
    change t.1+(t.2+t.2)=t.1+t.2 at wrong
    have e := add_left_cancel wrong
    exact nz (add_left_cancel (show t.2+t.2=t.2+0 by simpa using e))

end RicciFlow.Geometrization.CompatibleMass

end

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam SeamIteration MixedSeamClass
open SimplicialVolume
namespace RicciFlow.Geometrization.BoundaryNorm

def UniformTorusFill (C : ℝ) : Prop :=
  ∀ a : expression Tor 2, (∃ k : K.X 3, K.d 3 2 k = chain a) →
    ∃ k : expression Tor 3, K.d 3 2 (chain k) = chain a ∧ mass k ≤ C * mass a

def EfficientRim (Q : TopCat.{0}) (q : Tor ⟶ Q)
    (b : homology Q (markedBoundary q) 3) (L : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (w : expression Q 3) (v : expression Tor 2),
    Represents w b ∧ AbsoluteRep (chain v) squareClass ∧
    (CS.obj Q).d 3 2 (chain w) = (CS.map q).f 2 (chain v) ∧ mass w ≤ L+δ ∧ mass v < δ

theorem coefficient_sum_nonnegative {X : TopCat.{0}} {n : ℕ} (w : expression X n) : 0 ≤ mass w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => exact add_nonneg (abs_nonneg a.1) ih

private theorem chain_id {n : ℕ} (x : K.X n) : (CS.map (𝟙 Tor)).f n x = x :=
  ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f n) (CS.map_id Tor)) x

/-- The uniform boundary condition applies to the difference of any two representatives
of the marked square class. This gives a bound in terms of both lists of coefficients. -/
theorem fill_difference {C : ℝ} (bound : UniformTorusFill C)
    (s v : expression Tor 2) (hs : AbsoluteRep (chain s) squareClass)
    (hv : AbsoluteRep (chain v) squareClass) :
    ∃ k : expression Tor 3, K.d 3 2 (chain k) = chain s - chain v ∧
      mass k ≤ C*(mass s+mass v) := by
  obtain ⟨a,ha,sa⟩ := hs
  obtain ⟨b,hb,sb⟩ := hv
  obtain ⟨k,dk⟩ := correcting_chain K a b (sa.trans sb.symm)
  let delta := addPushed s (𝟙 Tor) v (-1)
  have val : chain delta = chain s - chain v := by
    have eq := addPushed_chain s (𝟙 Tor) v (-1)
    rw [chain_id,neg_one_smul] at eq
    exact eq.trans (sub_eq_add_neg _ _).symm
  have weight : mass delta = mass s + mass v := by
    have eq := addPushed_mass s (𝟙 Tor) v (-1)
    norm_num at eq
    exact eq
  rw [ha,hb] at dk
  obtain ⟨x,dx,small⟩ := bound delta ⟨k,dk.trans val.symm⟩
  exact ⟨x,dx.trans val,small.trans_eq (congrArg (C*·) weight)⟩

private theorem push_into_boundary {Q : TopCat.{0}} (q : Tor ⟶ Q) (n : ℕ) (c : K.X n) :
    (relativeProjection Q (markedBoundary q) TorusSquare.coeff).f n ((CS.map q).f n c) = 0 := by
  let e := chartImage q
  let i := CollarDetection.intoM Q (markedBoundary q)
  have ident : e ≫ i = q := by ext x : 1; rfl
  have eq : (CS.map q).f n c = (relativeInclusion Q (markedBoundary q) TorusSquare.coeff).f n
      ((CS.map e).f n c) := by
    exact (congrArg (fun l => (CS.map l).f n c) ident.symm).trans
      (ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f n) (CS.map_comp e i)) c)
  rw [eq]
  exact ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f n)
    (relativeInclusion_projection Q (markedBoundary q) TorusSquare.coeff)) _

set_option maxHeartbeats 2500000 in
/-- Modify a near-optimal representative within its boundary while imposing the exact
prescribed square. Its relative class is unchanged and the extra mass is quantified. -/
theorem adjust_prescribed_boundary {Q : TopCat.{0}} (q : Tor ⟶ Q)
    (b : homology Q (markedBoundary q) 3) (w : expression Q 3)
    (v s : expression Tor 2) (rep : Represents w b) (hv : AbsoluteRep (chain v) squareClass)
    (hs : AbsoluteRep (chain s) squareClass) (dw : (CS.obj Q).d 3 2 (chain w) = (CS.map q).f 2 (chain v))
    {C : ℝ} (fill : UniformTorusFill C) :
    ∃ w' : expression Q 3, Represents w' b ∧ (CS.obj Q).d 3 2 (chain w') = (CS.map q).f 2 (chain s) ∧
      mass w' ≤ mass w + C*(mass s+mass v) := by
  obtain ⟨k,dk,km⟩ := fill_difference fill s v hs hv
  let w' := addPushed w q k 1
  have val : chain w' = chain w + (CS.map q).f 3 (chain k) := by
    simpa only [one_smul] using addPushed_chain w q k 1
  have weight : mass w' = mass w+mass k := by simpa only [abs_one,one_mul] using addPushed_mass w q k 1
  obtain ⟨x,hx,hb⟩ := rep
  refine ⟨w',⟨x,?_,hb⟩,?_,weight.le.trans (add_le_add le_rfl km)⟩
  · rw [val,map_add,push_into_boundary q 3 (chain k),add_zero,hx]
  · have com : (CS.obj Q).d 3 2 ((CS.map q).f 3 (chain k)) = (CS.map q).f 2 (K.d 3 2 (chain k)) :=
      ConcreteCategory.congr_hom ((CS.map q).comm 3 2) (chain k)
    rw [val,map_add,dw,com,dk,map_sub]
    abel

end RicciFlow.Geometrization.BoundaryNorm

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam SeamIteration SeamDilution ProductDilution MixedSeamClass
open ProductFiber RadialProduct SimplicialVolume CompatibleMass BoundaryNorm
namespace RicciFlow.Geometrization.EfficientGluing

/-- The two independent amenability inputs imply near-optimal representatives which still
match in the precise marking. Both entire three-chains and the seam correction are estimated. -/
theorem compatible_near_optimal (h : Torus ≃ₜ Torus) (Q : TopCat.{0}) (q : Tor ⟶ Q)
    (b : homology Q (markedBoundary q) 3)
    (orientation : relativeConnecting Q (markedBoundary q) TorusSquare.coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass)
    (L C : ℝ) (nonnegative : 0 ≤ C) (efficient : EfficientRim Q q b L) (ubc : UniformTorusFill C) :
    ∃ (u : homology (TopCat.of P) productRim 3) (d : ℤ), u ≠ 0 ∧
      relativeConnecting (TopCat.of P) productRim TorusSquare.coeff 2 u = -orientedRim ∧
      (d=1 ∨ d= -1) ∧ ∀ η : ℝ, 0<η → ∃ c : Lists h Q q u b d,
        controlled c + mass c.secondChain < L + η := by
  obtain ⟨u,d,nz,du,sg,small⟩ := arbitrarily_small_matching h Q q b orientation
  refine ⟨u,d,nz,du,sg,fun η pos => ?_⟩
  let δ := η/(3+2*C)
  have den : 0<3+2*C := by linarith
  have dp : 0<δ := div_pos pos den
  have de : δ*(3+2*C) = η := div_mul_cancel₀ _ den.ne'
  obtain ⟨c,cm⟩ := small δ dp
  obtain ⟨w,v,wr,vr,dw,mw,mv⟩ := efficient δ dp
  obtain ⟨w',wr',dw',mw'⟩ := adjust_prescribed_boundary q b w v c.secondSquare wr vr c.second_mark dw ubc
  let fresh : Lists h Q q u b d := { c with secondChain := w',second_rep := wr',second_boundary := dw' }
  have bound : mass c.secondSquare < δ := by
    unfold controlled at cm
    linarith [coefficient_sum_nonnegative c.productChain,coefficient_sum_nonnegative c.firstSquare,
      coefficient_sum_nonnegative c.correction]
  have loss := mul_le_mul_of_nonneg_left (add_le_add bound.le mv.le) nonnegative
  refine ⟨fresh,?_⟩
  change controlled c + mass w' < L+η
  nlinarith

/-- A finite list for the actual joined cycle. The sign on the second piece is precisely
the signed degree of the selected torus identification. -/
def sewn {h : Torus ≃ₜ Torus} {Q : TopCat.{0}} {q : Tor ⟶ Q}
    {u : homology (TopCat.of P) productRim 3} {b : homology Q (markedBoundary q) 3} {d : ℤ}
    (c : Lists h Q q u b d) {M : TopCat.{0}} (i : TopCat.of P ⟶ M) (j : Q ⟶ M) : expression M 3 :=
  addPushed (addPushed (addPushed [] i c.productChain 1) j c.secondChain (d:ℝ)) (q ≫ j) c.correction 1

theorem sewn_value {h : Torus ≃ₜ Torus} {Q : TopCat.{0}} {q : Tor ⟶ Q}
    {u : homology (TopCat.of P) productRim 3} {b : homology Q (markedBoundary q) 3} {d : ℤ}
    (c : Lists h Q q u b d) {M : TopCat.{0}} (i : TopCat.of P ⟶ M) (j : Q ⟶ M) :
    chain (sewn c i j) = (TorusSeam.CS.map i).f 3 (chain c.productChain) +
      (d:ℝ) • (TorusSeam.CS.map j).f 3 (chain c.secondChain) +
      (TorusSeam.CS.map (q ≫ j)).f 3 (chain c.correction) := by
  simp only [sewn,addPushed_chain,chain,one_smul,zero_add]

theorem sewn_mass {h : Torus ≃ₜ Torus} {Q : TopCat.{0}} {q : Tor ⟶ Q}
    {u : homology (TopCat.of P) productRim 3} {b : homology Q (markedBoundary q) 3} {d : ℤ}
    (c : Lists h Q q u b d) (sg : d=1 ∨ d= -1) {M : TopCat.{0}} (i : TopCat.of P ⟶ M) (j : Q ⟶ M) :
    mass (sewn c i j) ≤ controlled c + mass c.secondChain := by
  have sign : |(d:ℝ)| = 1 := by rcases sg with rfl | rfl <;> norm_num
  simp only [sewn,addPushed_mass,mass,abs_one,sign,one_mul,zero_add,controlled]
  linarith [coefficient_sum_nonnegative c.firstSquare,coefficient_sum_nonnegative c.secondSquare]

end RicciFlow.Geometrization.EfficientGluing

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open RicciFlow.Geometrization TorusSquare TorusSeam CollarDetection SeamIteration SeamDilution
open ProductFiber RadialProduct MixedSeamClass CompatibleMass BoundaryNorm EfficientGluing SimplicialVolume
namespace RicciFlow.Geometrization.EfficientClosed

/-- A marked open collar decomposition with the two piece maps. Each equation is an
equality of continuous maps in the genuine topological cover. -/
structure Cover (h : Torus ≃ₜ Torus) (Q : TopCat.{0}) (q : Tor ⟶ Q) (M : TopCat.{0}) where
  U : Set M
  V : Set M
  openU : IsOpen U
  openV : IsOpen V
  cover : ∀ x : M, x ∈ U ∨ x ∈ V
  mark : Tor ⟶ overlap M U V
  radial : overlap M U V ⟶ Tor
  retract : mark ≫ radial = 𝟙 Tor
  productMap : TopCat.of P ⟶ TopCat.of U
  secondMap : Q ⟶ TopCat.of V
  onProduct : p ≫ productMap = ((E h).hom ≫ mark) ≫ leftIn M U V
  onSecond : q ≫ secondMap = mark ≫ rightIn M U V

variable {h : Torus ≃ₜ Torus} {Q M : TopCat.{0}} {q : Tor ⟶ Q}
abbrev δ (g : Cover h Q q M) :=
  singularMayerVietorisConnectingMap TorusSquare.coeff M g.U g.V g.openU g.openV g.cover 2
abbrev productToM (g : Cover h Q q M) := g.productMap ≫ intoM M g.U
abbrev secondToM (g : Cover h Q q M) := g.secondMap ≫ intoM M g.V

private theorem cmp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (v : (TorusSeam.CS.obj X).X n) :
    (TorusSeam.CS.map (f ≫ g)).f n v = (TorusSeam.CS.map g).f n ((TorusSeam.CS.map f).f n v) :=
  ConcreteCategory.congr_hom (congrArg (fun k => HomologicalComplex.Hom.f k n) (TorusSeam.CS.map_comp f g)) v
private theorem dh {X Y : TopCat.{0}} (f : X ⟶ Y) (v : (TorusSeam.CS.obj X).X 3) :
    (TorusSeam.CS.obj Y).d 3 2 ((TorusSeam.CS.map f).f 3 v) =
      (TorusSeam.CS.map f).f 2 ((TorusSeam.CS.obj X).d 3 2 v) :=
  ConcreteCategory.congr_hom ((TorusSeam.CS.map f).comm 3 2) v

set_option maxHeartbeats 3000000 in
/-- The *same bounded finite list* appearing in the norm estimate represents a class whose
Mayer–Vietoris boundary reads as the signed unit square in the true marked overlap. -/
theorem detected_list (g : Cover h Q q M) {u : homology (TopCat.of P) productRim 3}
    {b : homology Q (markedBoundary q) 3} {d : ℤ} (c : Lists h Q q u b d) :
    ∃ z : (TorusSeam.CS.obj M).cycles 3,
      (TorusSeam.CS.obj M).iCycles 3 z = chain (sewn c (productToM g) (secondToM g)) ∧
      TorusSeam.H₂.map g.radial (δ g ((TorusSeam.CS.obj M).homologyπ 3 z)) =
        -(TorusSeam.H₂.map (E h).hom squareClass) ∧ (TorusSeam.CS.obj M).homologyπ 3 z ≠ 0 := by
  let F := (E h).hom
  let m := F ≫ g.mark
  let J := TorusSeam.CS.obj (overlap M g.U g.V)
  let left := leftIn M g.U g.V
  let right := rightIn M g.U g.V
  let k := g.mark ≫ right
  let a := (TorusSeam.CS.map g.productMap).f 3 (chain c.productChain)
  let b' := (d:ℝ) • (TorusSeam.CS.map g.secondMap).f 3 (chain c.secondChain) +
    (TorusSeam.CS.map k).f 3 (chain c.correction)
  obtain ⟨x,hx,rep⟩ := c.first_mark
  let pos := HomologicalComplex.cyclesMap (TorusSeam.CS.map m) 2 x
  have iz : J.iCycles 2 (-pos) = -(TorusSeam.CS.map m).f 2 (chain c.firstSquare) :=
    ((J.iCycles 2).hom.map_neg pos).trans (congrArg Neg.neg
      ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (TorusSeam.CS.map m) 2) x).trans
        (congrArg ((TorusSeam.CS.map m).f 2) hx)))
  have mz : J.homologyπ 2 (-pos) = -(TorusSeam.H₂.map m squareClass) :=
    ((J.homologyπ 2).hom.map_neg pos).trans (congrArg Neg.neg
      ((ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (TorusSeam.CS.map m) 2) x).symm.trans
        (congrArg (TorusSeam.H₂.map m) rep)))
  have back : m ≫ g.radial = F := by
    change (F ≫ g.mark) ≫ g.radial = F
    rw [Category.assoc,g.retract,Category.comp_id]
  have rd : TorusSeam.H₂.map g.radial (J.homologyπ 2 (-pos)) = -(TorusSeam.H₂.map F squareClass) :=
    (congrArg (TorusSeam.H₂.map g.radial) mz).trans (((TorusSeam.H₂.map g.radial).hom.map_neg _).trans
      (congrArg Neg.neg ((ConcreteCategory.congr_hom (TorusSeam.H₂.map_comp m g.radial).symm squareClass).trans
        (congrArg (fun f => TorusSeam.H₂.map f squareClass) back))))
  have nz : J.homologyπ 2 (-pos) ≠ 0 := by
    intro zero
    have fzero : TorusSeam.H₂.map F squareClass = 0 := neg_eq_zero.mp (rd.symm.trans
      ((congrArg (TorusSeam.H₂.map g.radial) zero).trans (TorusSeam.H₂.map g.radial).hom.map_zero))
    exact squareClass_ne_zero ((TorusSeam.H₂.mapIso (E h)).toLinearEquiv.injective
      (fzero.trans (TorusSeam.H₂.map F).hom.map_zero.symm))
  have ha : (TorusSeam.CS.obj (TopCat.of g.U)).d 3 2 a = (TorusSeam.CS.map left).f 2 (J.iCycles 2 (-pos)) := by
    rw [iz,map_neg,show (TorusSeam.CS.obj (TopCat.of g.U)).d 3 2 a = _ from dh g.productMap _,
      c.product_boundary,map_neg,← cmp,← cmp,g.onProduct]
  have hb : (TorusSeam.CS.obj (TopCat.of g.V)).d 3 2 b' = -(TorusSeam.CS.map right).f 2 (J.iCycles 2 (-pos)) := by
    have merge : (TorusSeam.CS.map k).f 2 ((TorusSeam.CS.map F).f 2 (chain c.firstSquare)) =
        (TorusSeam.CS.map right).f 2 ((TorusSeam.CS.map m).f 2 (chain c.firstSquare)) := by
      rw [← cmp,← cmp]
      exact congrArg (fun l => (TorusSeam.CS.map l).f 2 (chain c.firstSquare)) (Category.assoc F g.mark right).symm
    have side : (TorusSeam.CS.map g.secondMap).f 2 ((TorusSeam.CS.map q).f 2 (chain c.secondSquare)) =
        (TorusSeam.CS.map k).f 2 (chain c.secondSquare) :=
      (cmp q g.secondMap _ _).symm.trans (congrArg (fun l => (TorusSeam.CS.map l).f 2 _) g.onSecond)
    change (TorusSeam.CS.obj (TopCat.of g.V)).d 3 2 (_ + _) = _
    rw [map_add,map_smul,dh,dh,c.second_boundary,c.correction_boundary,map_sub,map_smul,iz,map_neg,neg_neg,side,merge]
    abel
  obtain ⟨z,ic,img,nz'⟩ := detect_sewn_cycle M g.U g.V g.openU g.openV g.cover a b' (-pos) ha hb nz
  refine ⟨z,ic.trans ?_,(congrArg (TorusSeam.H₂.map g.radial) img).trans rd,nz'⟩
  rw [sewn_value]
  have ket : k ≫ intoM M g.V = q ≫ secondToM g :=
    (congrArg (· ≫ intoM M g.V) g.onSecond.symm).trans (Category.assoc q g.secondMap _)
  change _ + (TorusSeam.CS.map (intoM M g.V)).f 3 (_ + _) = _
  rw [map_add,map_smul,← cmp,← cmp,← cmp,ket,add_assoc]

/-- The two quantitative inputs control a nonzero absolute three-cycle of mass below L+η
in the same marked collar, for every positive tolerance. No abstract glued class is assumed. -/
theorem efficient_detected_cycle (g : Cover h Q q M) (b : homology Q (markedBoundary q) 3)
    (orientation : relativeConnecting Q (markedBoundary q) TorusSquare.coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass)
    (L C : ℝ) (nonnegative : 0 ≤ C) (efficient : EfficientRim Q q b L) (ubc : UniformTorusFill C)
    (η : ℝ) (positive : 0<η) :
    ∃ (v : expression M 3) (z : (TorusSeam.CS.obj M).cycles 3),
      (TorusSeam.CS.obj M).iCycles 3 z = chain v ∧ mass v < L+η ∧
      TorusSeam.H₂.map g.radial (δ g ((TorusSeam.CS.obj M).homologyπ 3 z)) =
        -(TorusSeam.H₂.map (E h).hom squareClass) ∧ (TorusSeam.CS.obj M).homologyπ 3 z ≠ 0 := by
  obtain ⟨_,_,_,_,sg,small⟩ := compatible_near_optimal h Q q b orientation L C nonnegative efficient ubc
  obtain ⟨c,cm⟩ := small η positive
  obtain ⟨z,iz,img,nz⟩ := detected_list g c
  exact ⟨sewn c (productToM g) (secondToM g),z,iz,(sewn_mass c sg _ _).trans_lt cm,img,nz⟩

end RicciFlow.Geometrization.EfficientClosed

end

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicTopology DifferentialGeometry.Homology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold
open RicciFlow.Geometrization TorusSquare TorusSeam CollarDetection ClosedSeam SeamDilution SeamIteration
open ProductFiber RadialProduct MixedSeamClass EfficientClosed SimplicialVolume BoundaryNorm
open Set
namespace RicciFlow.Geometrization.OrientedBound

/-- A closed cut with a genuine two-sided torus collar supplies the open geometry required
by the chain estimate. The product marking agrees with the given arbitrary gluing. -/
theorem cover_of_closed_cut (M : TopCat.{0}) (A B : Set M) (e : Tor ⟶ M)
    (collar : TwoSidedCollar e) (un : A ∪ B = univ) (meet : A ∩ B = range e)
    (clA : closure (A \ B) = A) (clB : closure (B \ A) = B)
    (side : P ≃ₜ A) (h : Torus ≃ₜ Torus)
    (marking : p ≫ (TopCat.isoOfHomeo (X:=TopCat.of P) (Y:=TopCat.of A) side).hom =
      (E h).hom ≫ seamIn e A (meet.symm.subset.trans inter_subset_left)) :
    Nonempty (Cover h (TopCat.of B) (seamIn e B (meet.symm.subset.trans inter_subset_right)) M) := by
  have ac : IsClosed A := clA ▸ isClosed_closure
  have bc : IsClosed B := clB ▸ isClosed_closure
  have af : frontier A = range e := (frontier_eq_inter_of_closure_sdiff_eq un clA clB).trans meet
  have bf : frontier B = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq ((union_comm _ _).trans un) clB clA).trans ((inter_comm _ _).trans meet)
  obtain ⟨d,_,_,_,hUV,hI⟩ := collar.exists_open_cover_of_closed_cover un meet clA clB
  let U := d.domainNeighborhood A
  let V := d.reverse.domainNeighborhood B
  let chart : (Torus×ℝ) ≃ₜ (U ∩ V : Set M) := d.homeomorphRange.trans (Homeomorph.setCongr hI.symm)
  let j : Tor ⟶ overlap M U V := TopCat.ofHom
    ⟨fun t => chart (t,0),chart.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let r : overlap M U V ⟶ Tor := TopCat.ofHom
    ⟨fun t => (chart.symm t).1,continuous_fst.comp chart.symm.continuous⟩
  let a := TopCat.ofHom (d.domainInclusion ac af.subset)
  let b' := TopCat.ofHom (d.reverse.domainInclusion bc bf.subset)
  let α := (TopCat.isoOfHomeo (X:=TopCat.of P) (Y:=TopCat.of A) side).hom
  have am : seamIn e A (meet.symm.subset.trans inter_subset_left) ≫ a = j ≫ leftIn M U V := by
    ext t : 1
    exact Subtype.ext (d.zero_eq t).symm
  have bm : seamIn e B (meet.symm.subset.trans inter_subset_right) ≫ b' = j ≫ rightIn M U V := by
    ext t : 1
    exact Subtype.ext (d.zero_eq t).symm
  refine ⟨⟨U,V,d.isOpen_domainNeighborhood A,d.reverse.isOpen_domainNeighborhood B,
    fun x => hUV.symm.subset (mem_univ x),j,r,?_,α ≫ a,b',?_,bm⟩⟩
  · ext t : 1
    exact congrArg Prod.fst (chart.symm_apply_apply (t,0))
  · rw [← Category.assoc p,marking,Category.assoc,am,Category.assoc]

/-- With the top-dimensional orientation class and its standard collar sign specified,
all the bounded cycles represent the same class, for every tolerance. -/
theorem one_orientation_class {h : Torus ≃ₜ Torus} {Q M : TopCat.{0}} {q : Tor ⟶ Q}
    (g : Cover h Q q M) (b : homology Q (markedBoundary q) 3)
    (orientation : relativeConnecting Q (markedBoundary q) TorusSquare.coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass)
    (α : (TorusSeam.CS.obj M).homology 3)
    (spans : ∀ v : (TorusSeam.CS.obj M).homology 3, ∃ t : ℝ, v=t • α)
    (sign : TorusSeam.H₂.map g.radial (δ g α) = -(TorusSeam.H₂.map (E h).hom squareClass))
    (L C : ℝ) (nonnegative : 0≤C) (efficient : EfficientRim Q q b L) (ubc : UniformTorusFill C)
    (η : ℝ) (positive : 0<η) :
    ∃ c : expression M 3, AbsoluteRep (SimplicialVolume.chain c) α ∧ mass c < L+η := by
  obtain ⟨c,z,iz,small,img,_⟩ := efficient_detected_cycle g b orientation L C nonnegative efficient ubc η positive
  obtain ⟨t,ht⟩ := spans ((TorusSeam.CS.obj M).homologyπ 3 z)
  let B := -(TorusSeam.H₂.map (E h).hom squareClass)
  have nz : B ≠ 0 := by
    intro zero
    exact squareClass_ne_zero ((TorusSeam.H₂.mapIso (E h)).toLinearEquiv.injective
      ((neg_eq_zero.mp zero).trans (TorusSeam.H₂.map (E h).hom).hom.map_zero.symm))
  have scalar : (t:ℝ) • B = (1:ℝ) • B := by
    have eq := (congrArg (fun v => TorusSeam.H₂.map g.radial (δ g v)) ht).symm.trans img
    change TorusSeam.H₂.map g.radial (δ g (t • α)) = B at eq
    have scale : TorusSeam.H₂.map g.radial (δ g (t • α)) = t • B :=
      (congrArg (TorusSeam.H₂.map g.radial) ((δ g).hom.map_smul _ _)).trans
        (((TorusSeam.H₂.map g.radial).hom.map_smul _ _).trans (congrArg (t • ·) sign))
    exact (scale.symm.trans eq).trans (one_smul ℝ B).symm
  have one := smul_left_injective ℝ nz scalar
  exact ⟨c,⟨z,iz,ht.trans ((congrArg (· • α) one).trans (one_smul ℝ α))⟩,small⟩

/-- Quantified efficiency on the oriented compact piece and uniform filling on its marked
torus give the actual upper bound on the (absolute) simplicial seminorm of the closed class. -/
theorem closed_class_norm_le {h : Torus ≃ₜ Torus} {Q M : TopCat.{0}} {q : Tor ⟶ Q}
    (g : Cover h Q q M) (b : homology Q (markedBoundary q) 3)
    (orientation : relativeConnecting Q (markedBoundary q) TorusSquare.coeff 2 b =
      TorusSeam.H₂.map (chartImage q) squareClass)
    (α : (TorusSeam.CS.obj M).homology 3)
    (spans : ∀ v : (TorusSeam.CS.obj M).homology 3, ∃ t : ℝ, v=t • α)
    (sign : TorusSeam.H₂.map g.radial (δ g α) = -(TorusSeam.H₂.map (E h).hom squareClass))
    (L C : ℝ) (nonnegative : 0≤C) (efficient : EfficientRim Q q b L) (ubc : UniformTorusFill C) :
    SimplicialVolume.closedNorm α ≤ L := by
  apply SimplicialVolume.closedNorm_le_of_lists
  intro η hp
  obtain ⟨c,⟨z,iz,zu⟩,bound⟩ := one_orientation_class g b orientation α spans sign L C nonnegative efficient ubc η hp
  exact ⟨c,z,iz,zu,bound⟩


end RicciFlow.Geometrization.OrientedBound

end
#print axioms RicciFlow.Geometrization.BoundaryNorm.fill_difference
#print axioms RicciFlow.Geometrization.BoundaryNorm.adjust_prescribed_boundary
#print axioms RicciFlow.Geometrization.EfficientGluing.compatible_near_optimal
#print axioms RicciFlow.Geometrization.EfficientGluing.sewn_mass
#print axioms RicciFlow.Geometrization.EfficientClosed.detected_list
#print axioms RicciFlow.Geometrization.EfficientClosed.efficient_detected_cycle
#print axioms RicciFlow.Geometrization.OrientedBound.cover_of_closed_cut
#print axioms RicciFlow.Geometrization.OrientedBound.one_orientation_class
#print axioms RicciFlow.Geometrization.OrientedBound.closed_class_norm_le
