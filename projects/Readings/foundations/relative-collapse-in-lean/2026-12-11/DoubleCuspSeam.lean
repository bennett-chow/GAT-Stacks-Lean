/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspProfile
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

/-! # Gluing the two exact cusp ends to one another

The topological identity gluing is T² × S¹. Its prescribed metric has a corner across
the identified fiber in the signed product collar. Tested with Lean 4.35.0-rc3,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f and
mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry GC.Endpoint DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse
open scoped Topology Manifold ContDiff

namespace RicciFlow.Geometrization.DoubleCuspSeam

/-- The torus coordinate is unchanged while the height goes once around its circle. -/
def wrap : C(Torus × unitInterval, Torus × AddCircle (1 : ℝ)) :=
  ⟨fun p => (p.1, (p.2.val : AddCircle (1 : ℝ))),
    continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd))⟩

/-- Exactly corresponding points on the two boundary tori are identified. -/
theorem wrap_fibers (p q : Torus × unitInterval) :
    wrap p = wrap q ↔ p = q ∨ p.1 = q.1 ∧
      ((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0)) := by
  have collapse : ((1 : ℝ) : AddCircle (1 : ℝ)) = (0 : ℝ) := by simp
  have inject (x y : unitInterval) (hx : (x : ℝ) < 1) (hy : (y : ℝ) < 1)
      (equal : ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ))) : x = y :=
    Subtype.ext <| (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨x.property.1, by simpa only [zero_add] using hx⟩
      ⟨y.property.1, by simpa only [zero_add] using hy⟩).mp equal
  constructor
  · intro h
    have first : p.1 = q.1 := congrArg (fun u : Torus × AddCircle (1 : ℝ) => u.1) h
    have heights : ((p.2 : ℝ) : AddCircle (1 : ℝ)) = ((q.2 : ℝ) : AddCircle (1 : ℝ)) :=
      congrArg Prod.snd h
    by_cases hp : p.2 = 1
    · by_cases hq : q.2 = 1
      · exact Or.inl (Prod.ext first (hp.trans hq.symm))
      · have hqt : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.property.2 (fun e => hq (Subtype.ext e))
        refine Or.inr ⟨first, Or.inr ⟨hp, inject q.2 0 hqt (by norm_num) ?_⟩⟩
        rw [hp] at heights
        exact heights.symm.trans collapse
    · have hpt : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.property.2 (fun e => hp (Subtype.ext e))
      by_cases hq : q.2 = 1
      · refine Or.inr ⟨first, Or.inl ⟨inject p.2 0 hpt (by norm_num) ?_, hq⟩⟩
        rw [hq] at heights
        exact heights.trans collapse
      · have hqt : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.property.2 (fun e => hq (Subtype.ext e))
        exact Or.inl (Prod.ext first (inject _ _ hpt hqt heights))
  · rintro (rfl | ⟨first, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩)
    · rfl
    · exact Prod.ext first (by change ((p.2 : ℝ) : AddCircle (1 : ℝ)) = ((q.2 : ℝ) : _);
                               rw [hp, hq]; exact collapse.symm)
    · exact Prod.ext first (by change ((p.2 : ℝ) : AddCircle (1 : ℝ)) = ((q.2 : ℝ) : _);
                               rw [hp, hq]; exact collapse)

abbrev Glued := Quotient (Setoid.ker wrap)

/-- The quotient by the end identifications is homeomorphic to the three-torus. -/
def gluingHomeomorphism : Glued ≃ₜ Torus × Circle := by
  let f : Glued → Torus × AddCircle (1 : ℝ) := Quotient.lift wrap (fun _ _ h => h)
  have inj : Injective f := by
    rintro x y h
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q => exact Quotient.sound h
  have onto : Surjective f := by
    rintro ⟨t, z⟩
    obtain ⟨s, hs, he⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
    exact ⟨Quotient.mk _ (t, ⟨s, hs.1, hs.2.le⟩), Prod.ext rfl he⟩
  let e : Glued ≃ₜ Torus × AddCircle (1 : ℝ) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨inj, onto⟩) (Continuous.quotient_lift wrap.continuous _)
  exact e.trans ((Homeomorph.refl Torus).prodCongr (AddCircle.homeomorphCircle one_ne_zero))

/-- Include the marked seam using its bottom copy. The top copy gives the same points. -/
def seam : C(Torus, Glued) :=
  ⟨fun t => Quotient.mk _ (t, 0), continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩

theorem same_seam (t : Torus) :
    (Quotient.mk (Setoid.ker wrap) (t, 1) : Glued) = seam t :=
  Quotient.sound ((wrap_fibers _ _).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))

/-- Projection onto the original T² coordinate retracts the self-glued manifold to its seam. -/
theorem seam_incompressible (t : Torus) : Injective (FundamentalGroup.map seam t) := by
  let pr : C(Glued, Torus) := ContinuousMap.fst.comp (gluingHomeomorphism : C(Glued, Torus × Circle))
  exact DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse seam pr (fun _ => rfl) t

/-- Keep both ends of the cut distinct until reconstructing the quotient. -/
def closeCut : C(Torus × unitInterval, Glued) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The height coordinate in the global three-torus quotient. -/
def heightCircle : C(unitInterval, Circle) :=
  ⟨fun s => AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) (s.val : AddCircle (1 : ℝ)),
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).continuous.comp
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)⟩

def cutInProduct : C(Torus × unitInterval, Torus × Circle) :=
  (gluingHomeomorphism : C(Glued,Torus × Circle)).comp closeCut

private theorem heightCircle_zero : heightCircle 0 = 1 := by
  change AddCircle.homeomorphCircle _ ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
  simp only [AddCircle.coe_zero,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]

theorem cutInProduct_base : cutInProduct ((1,1),0) = ((1,1),1) := Prod.ext rfl heightCircle_zero

private theorem mapOfEq_at_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) : FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext h
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- The reconstructed image of each loop in the whole cut piece has zero height winding. -/
theorem cut_loops_have_zero_height (h : FundamentalGroup (Torus × unitInterval) ((1,1),0)) :
    FundamentalGroup.map (ContinuousMap.snd : C(Torus × Circle,Circle)) ((1,1),1)
      (FundamentalGroup.mapOfEq cutInProduct cutInProduct_base h) = 1 := by
  let pr : C(Torus × unitInterval,unitInterval) := ContinuousMap.snd
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)
  let sh : C(Torus × Circle,Circle) := ContinuousMap.snd
  let x₀ : Torus × unitInterval := ((1,1),0)
  let y₀ : Torus × Circle := ((1,1),1)
  let z₀ : Circle := 1
  have h₁ := fundamentalGroup_mapOfEq_comp (x := x₀) (y := y₀) (z := z₀)
    cutInProduct sh cutInProduct_base rfl
  have h₂ := fundamentalGroup_mapOfEq_comp (x := x₀) (y := (0 : unitInterval)) (z := z₀)
    pr heightCircle rfl heightCircle_zero
  have agree : ((FundamentalGroup.mapOfEq sh (rfl : sh y₀ = z₀)).comp (FundamentalGroup.mapOfEq cutInProduct cutInProduct_base) :
      FundamentalGroup (Torus × unitInterval) x₀ →* FundamentalGroup Circle z₀) =
      (FundamentalGroup.mapOfEq heightCircle heightCircle_zero).comp (FundamentalGroup.mapOfEq pr (rfl : pr x₀ = 0)) := h₁.symm.trans h₂
  have eqhom : (FundamentalGroup.map sh y₀).comp (FundamentalGroup.mapOfEq cutInProduct cutInProduct_base) =
      (FundamentalGroup.mapOfEq heightCircle heightCircle_zero).comp (FundamentalGroup.mapOfEq pr (rfl : pr x₀ = 0)) := by
    rw [← mapOfEq_at_image sh y₀]
    exact agree
  have eq := congrArg (fun f : FundamentalGroup (Torus × unitInterval) ((1,1),0) →* FundamentalGroup Circle 1 => f h) eqhom
  have hu : (FundamentalGroup.mapOfEq pr (rfl : pr x₀ = 0) h : FundamentalGroup unitInterval 0) = (1 : FundamentalGroup unitInterval 0) := Subsingleton.elim _ _
  exact eq.trans ((congrArg (FundamentalGroup.mapOfEq heightCircle heightCircle_zero) hu).trans (map_one _))

/-- A second torus in the reconstructed product uses the height circle as its second factor. -/
def transverse : C(Torus,Torus × Circle) :=
  ⟨fun p => ((p.1,1),p.2), (continuous_fst.prodMk continuous_const).prodMk continuous_snd⟩

/-- The projection onto the first and third circles retracts the product onto this torus. -/
theorem transverse_incompressible (p : Torus) : Injective (FundamentalGroup.map transverse p) := by
  let r : C(Torus × Circle,Torus) := ⟨fun q => (q.1.1,q.2), (continuous_fst.comp continuous_fst).prodMk continuous_snd⟩
  exact injective_fundamentalGroup_map_of_leftInverse transverse r (fun _ => rfl) p

/-- Although this torus is incompressible, a particular one of its loops does not lie
in any conjugate of the image of the fundamental group of the single cut piece. -/
theorem transverse_winding_excludes_cut_piece :
    ∃ γ : FundamentalGroup Torus (1,1), ∀ (c : FundamentalGroup (Torus × Circle) ((1,1),1))
      (h : FundamentalGroup (Torus × unitInterval) ((1,1),0)),
      FundamentalGroup.map transverse (1,1) γ ≠ c * FundamentalGroup.mapOfEq cutInProduct cutInProduct_base h * c⁻¹ := by
  let lift := fundamentalGroupCircleEquivInt.symm (Multiplicative.ofAdd (1 : ℤ))
  have nz : lift ≠ 1 := by
    intro he
    have bad := congrArg (fun k => (fundamentalGroupCircleEquivInt k).toAdd) he
    change ((fundamentalGroupCircleEquivInt (fundamentalGroupCircleEquivInt.symm _)).toAdd) =
      (fundamentalGroupCircleEquivInt 1).toAdd at bad
    rw [MulEquiv.apply_symm_apply,map_one fundamentalGroupCircleEquivInt] at bad
    exact one_ne_zero (α := ℤ) bad
  let γ := (fundamentalGroupProdEquiv (1 : Circle) (1 : Circle)).symm (1,lift)
  refine ⟨γ,?_⟩
  intro c h he
  let height : C(Torus × Circle,Circle) := ContinuousMap.snd
  have vertical : FundamentalGroup.map height ((1,1),1) (FundamentalGroup.map transverse (1,1) γ) = lift := by
    have hm := congrArg (fun f : FundamentalGroup Torus (1,1) →* FundamentalGroup Circle 1 => f γ)
      (GC.Topology.fundamentalGroup_map_comp transverse height (1,1))
    change FundamentalGroup.map ContinuousMap.snd (1,1) γ = _ at hm
    exact hm.symm.trans (congrArg Prod.snd ((fundamentalGroupProdEquiv (1 : Circle) (1 : Circle)).apply_symm_apply (1,lift)))
  apply nz
  rw [← vertical,he,map_mul,map_mul,map_inv,cut_loops_have_zero_height,mul_one,mul_inv_cancel]
  rfl

/-- Signed unit-speed height across the identity gluing, in the two original end charts. -/
def originalHeight (s : ℝ) : ℝ := if 0 ≤ s then s else 240 + s

/-- The actual squared horizontal warp coefficient of the prescribed double-cusp metric. -/
def horizontalCoefficient (a s : ℝ) : ℝ := (doubleCuspWarp a (originalHeight s)) ^ 2

theorem horizontal_metric (a : ℝ) (ha : 0 < a) (s : ℝ) (t : Torus) (v w : TangentSpace torusModel t) :
    (doubleCuspRealMetric a ha).inner (originalHeight s, t) (0, v) (0, w) =
      horizontalCoefficient a s * standardCuspTorusMetric.inner t v w := by
  erw [doubleCuspRealMetric, SmoothRiemannianMetric.warpedProduct_inner]
  change inner ℝ (0 : ℝ) 0 + horizontalCoefficient a s * standardCuspTorusMetric.inner t v w =
    horizontalCoefficient a s * standardCuspTorusMetric.inner t v w
  simp

/-- On both sides of the seam the same continued coefficient equals a² exp(−|s|). -/
theorem horizontal_coefficient_at_seam (a s : ℝ) (hs : |s| < 100) :
    horizontalCoefficient a s = a ^ 2 * Real.exp (-|s|) := by
  have bounds := abs_lt.mp hs
  have log_eq : doubleCuspLogProfile (originalHeight s) = -|s| / 2 := by
    by_cases nonneg : 0 ≤ s
    · rw [originalHeight, ite_eq_left nonneg, doubleCuspLogProfile_left (by linarith), abs_of_nonneg nonneg]
    · rw [originalHeight, ite_eq_right nonneg, doubleCuspLogProfile_right (by linarith),
        abs_of_neg (lt_of_not_ge nonneg)]
      ring
  rw [horizontalCoefficient, doubleCuspWarp, log_eq, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  ring_nf

/-- The two end charts give opposite normal derivatives of the squared horizontal length. -/
theorem seam_one_sided_derivatives (a : ℝ) :
    HasDerivWithinAt (horizontalCoefficient a) (a ^ 2) (Iic 0) 0 ∧
    HasDerivWithinAt (horizontalCoefficient a) (-(a ^ 2)) (Ici 0) 0 := by
  have near : Ioo (-100 : ℝ) 100 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have l : HasDerivAt (fun s : ℝ => a ^ 2 * Real.exp s) (a ^ 2) 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul (a ^ 2)
  have r : HasDerivAt (fun s : ℝ => a ^ 2 * Real.exp (-s)) (-(a ^ 2)) 0 := by
    simpa using (((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg 0)).const_mul (a ^ 2))
  constructor
  · apply l.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Iic
    filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with t ht left
    rw [horizontal_coefficient_at_seam _ _ (abs_lt.mpr ht), abs_of_nonpos left, neg_neg]
  · apply r.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with t ht right
    rw [horizontal_coefficient_at_seam _ _ (abs_lt.mpr ht), abs_of_nonneg right]

/-- The topological self-gluing does not continue the prescribed metric smoothly through
the signed product collar: the two one-sided derivatives disagree for every positive scale. -/
theorem horizontal_coefficient_not_differentiable (a : ℝ) (ha : 0 < a) :
    ¬ DifferentiableAt ℝ (horizontalCoefficient a) 0 := by
  intro h
  obtain ⟨left, right⟩ := seam_one_sided_derivatives a
  have hl := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt left
  have hr := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt right
  nlinarith [sq_pos_of_pos ha]

#print axioms wrap_fibers
#print axioms gluingHomeomorphism
#print axioms seam_incompressible
#print axioms cut_loops_have_zero_height
#print axioms transverse_incompressible
#print axioms transverse_winding_excludes_cut_piece
#print axioms horizontal_metric
#print axioms horizontal_coefficient_at_seam
#print axioms seam_one_sided_derivatives
#print axioms horizontal_coefficient_not_differentiable

end RicciFlow.Geometrization.DoubleCuspSeam
