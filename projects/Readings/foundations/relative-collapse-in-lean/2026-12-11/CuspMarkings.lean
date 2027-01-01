/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarProduct
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity
import DifferentialGeometry.Topology.Attachment.Homeomorph
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree

/-! # The original cusp tori and the glued core

A standalone reader companion for the Ricci Flow Stacks Project.
Lean 4.35.0-rc3, DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry GC.Endpoint GC.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Geometrization.CollapseBoundary
universe u

/-- Equal embedded images determine a unique pointwise change of parameters. -/
theorem unique_reparametrization {S T X : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace X] (a : S → X) (b : T → X) (ha : Topology.IsEmbedding a)
    (hb : Topology.IsEmbedding b) (h : range a = range b) :
    ∃! e : S ≃ₜ T, ∀ s, b (e s) = a s := by
  let e := (ha.toHomeomorph.trans (Homeomorph.setCongr h)).trans hb.toHomeomorph.symm
  have he (s : S) : b (e s) = a s := by
    have hcancel := hb.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr h (ha.toHomeomorph s))
    exact congrArg Subtype.val hcancel
  refine ⟨e, he, fun f hf => ?_⟩
  ext s
  exact hb.injective ((hf s).trans (he s).symm)


variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W g K δ) (G : RawGraphPresentation W)

/-- The two embeddings of the same boundary torus may use different coordinates.
The matching label fixes a unique reparametrization. Its correction, applied before reconstruction,
identifies every marked boundary point. -/
theorem labelled_boundary_gluing (i : Fin B.count) (j : Fin G.externalCount)
    (h : range (G.external.torusMap j) = B.component i) :
    ∃! e : Torus ≃ₜ Torus,
      ∀ t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j (e t))) =
        (B.collar i).toFun (t, halfZero) := by
  let a := fun t : Torus => (B.collar i).toFun (t, halfZero)
  have ha : Topology.IsEmbedding a :=
    ((B.collar i).boundary_param.1.continuous.isClosedEmbedding
      (B.collar i).boundary_param.2.1).isEmbedding
  have hmark (t : Torus) :
      G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j t)) =
        G.external.torusMap j t := by
    exact G.marked_collar j (t, halfZero) (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨e, he, hu⟩ := unique_reparametrization a (G.external.torusMap j) ha
    (G.external.torusMap_isEmbedding j) ((B.collar i).boundary_image.trans h.symm)
  exact ⟨e, fun t => (hmark (e t)).trans (he t),
    fun f hf => hu f fun t => (hmark (f t)).symm.trans (hf t)⟩

/-- The two finite connected partitions of the actual boundary agree. Disjoint exterior
collars force the matching bijection itself to be unique. -/
theorem unique_boundary_labels :
    ∃! labels : Fin B.count ≃ Fin G.externalCount,
      ∀ i, range (G.external.torusMap (labels i)) = B.component i := by
  obtain ⟨labels, hlabels⟩ := G.external_matching B
  have htarget (j : Fin G.externalCount) (t : Torus) :
      G.external.torusMap j t ∈ (G.external.collar j).target := by
    apply (G.external.collar j).map_source
    rw [G.external.source_eq]
    change (0 : ℝ) < 1
    norm_num
  refine ⟨labels, hlabels, fun f hf => Equiv.ext fun i => ?_⟩
  by_contra hne
  let t : Torus := (1, 1)
  have hother : G.external.torusMap (f i) t ∈ range (G.external.torusMap (labels i)) := by
    rw [hlabels, ← hf]
    exact mem_range_self t
  obtain ⟨s, hs⟩ := hother
  exact Set.disjoint_left.mp (G.external.disjoint hne) (htarget (f i) t) (hs ▸ htarget (labels i) s)
/-- The change between a cusp chart of order K+1 and the graph's smooth exterior chart
has order K+1 in both directions. -/
theorem boundary_change_regularity (i : Fin B.count) (j : Fin G.externalCount)
    (e : Torus ≃ₜ Torus) (matchingPoints : ∀ t, G.external.torusMap j (e t) = (B.collar i).toFun (t, halfZero)) :
    ContMDiff torusModel torusModel (K + 1) e ∧
      ContMDiff torusModel torusModel (K + 1) e.symm := by
  let a := fun t : Torus => (B.collar i).toFun (t, halfZero)
  let c := G.external.collar j
  have ha := (B.collar i).boundary_param
  have hz (t : Torus) : (t, halfZero) ∈ c.source := by
    rw [show c.source = halfCollarSource from G.external.source_eq j]
    change (0 : ℝ) < 1
    norm_num
  have hmatch (t : Torus) : c (e t, halfZero) = a t := matchingPoints t
  have htarget (t : Torus) : a t ∈ c.target := hmatch t ▸ c.map_source (hz (e t))
  have hread (t : Torus) : c.symm (a t) = (e t, halfZero) := by
    rw [← hmatch t]
    exact c.left_inv (hz _)
  have hc : ContMDiffOn W.model halfCollarModel (K + 1) c.symm c.target :=
    c.symm.contMDiffOn.of_le (by simp)
  have hcoords := hc.comp_contMDiff ha.1 htarget
  have hf : ContMDiff torusModel torusModel (K + 1) e := by
    have h := contMDiff_fst.comp hcoords
    convert h using 1
    funext t
    exact (congrArg Prod.fst (hread t)).symm
  have hn : ((K : ℕ∞ω) + 1) ≠ 0 := by simp
  have hcomp : G.external.torusMap j ∘ e = a := funext matchingPoints
  have hinv (p : Torus) : (mfderiv torusModel torusModel e p).IsInvertible := by
    have H := ha.2.2.1 p
    change Injective (mfderiv torusModel W.model a p) at H
    rw [← hcomp, mfderiv_comp p ((G.external.torusMap_smooth j).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt hn)] at H
    have inj : Injective (mfderiv torusModel torusModel e p) :=
      fun _ _ hx => H (congrArg (mfderiv torusModel W.model (G.external.torusMap j) (e p)) hx)
    have surj : Surjective (mfderiv torusModel torusModel e p) :=
      LinearMap.injective_iff_surjective.mp inj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj), rfl⟩
  have hi := DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
    (K + 1) (by omega) e.toOpenPartialHomeomorph (by simpa using hf.contMDiffOn)
    (fun p _ => hinv p)
  exact ⟨hf, contMDiffOn_univ.mp (by simpa using hi)⟩

/-- The two finite-regularity boundary parametrizations differ by exactly one diffeomorphism,
with pointwise agreement on the actual graph quotient. -/
theorem labelled_boundary_diffeomorphism (i : Fin B.count) (j : Fin G.externalCount)
    (h : range (G.external.torusMap j) = B.component i) :
    ∃! d : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus,
      ∀ t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j (d t))) =
        (B.collar i).toFun (t, halfZero) := by
  obtain ⟨e, he, hu⟩ := labelled_boundary_gluing B G i j h
  have hm (t : Torus) :
      G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap j t)) =
        G.external.torusMap j t :=
    G.marked_collar j (t, halfZero) (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨hf, hi⟩ := boundary_change_regularity B G i j e fun t =>
    (hm (e t)).symm.trans (he t)
  let d : Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus :=
    ⟨e.toEquiv, hf, hi⟩
  refine ⟨d, he, fun f hpoints => ?_⟩
  exact Diffeomorph.ext fun t => congrArg (fun v : Torus ≃ₜ Torus => v t)
    (hu f.toHomeomorph hpoints)
open DifferentialGeometry.Topology

/-- The point in the original thin manifold to which the prescribed cusp gluing attaches. -/
def originalAttachment (φ : Fin B.count → Torus ≃ₜ Torus) (p : Fin B.count × Torus) :
    W.Carrier := (B.collar p.1).toFun (φ p.1 p.2, halfZero)

/-- The corresponding point in the quotient of the circle-fibered pieces. -/
def cutAttachment (labels : Fin B.count ≃ Fin G.externalCount)
    (e : Fin B.count → Torus → Torus) (φ : Fin B.count → Torus ≃ₜ Torus) (p : Fin B.count × Torus) : G.pairing.QuotientSpace :=
  G.pairing.quotientMap (G.cutExternal.torusMap (labels p.1) (e p.1 (φ p.1 p.2)))

/-- Glue all original cusp tori to the prescribed core maps. Replacing the thin manifold by
its reconstructed cut pieces preserves the entire quotient and fixes every point of the core. -/
theorem regluing_homeomorphism {H : Type*} [TopologicalSpace H]
    (core : Fin B.count × Torus → H) (φ : Fin B.count → Torus ≃ₜ Torus)
    (labels : Fin B.count ≃ Fin G.externalCount)
    (matched : ∀ i, range (G.external.torusMap (labels i)) = B.component i) :
    ∃ e : Fin B.count → Torus ≃ₘ^(K + 1)⟮torusModel, torusModel⟯ Torus,
      (∀ i t, G.reconstruction (G.pairing.quotientMap (G.cutExternal.torusMap (labels i) (e i t))) =
        (B.collar i).toFun (t, halfZero)) ∧ ∃ F : AdjunctionSpace core (cutAttachment B G labels (fun i => e i) φ) ≃ₜ
        AdjunctionSpace core (originalAttachment B φ),
      (∀ x : H, F (adjunctionCell core (cutAttachment B G labels (fun i => e i) φ) x) =
        adjunctionCell core (originalAttachment B φ) x) ∧
      (∀ y : G.pairing.QuotientSpace,
        F (adjunctionLower (cutAttachment B G labels (fun i => e i) φ) y) =
          adjunctionLower (originalAttachment B φ) (G.reconstruction y)) := by
  classical
  choose e he _ using fun i => labelled_boundary_diffeomorphism B G i (labels i) (matched i)
  have commutes (p : Fin B.count × Torus) :
      G.reconstruction (cutAttachment B G labels (fun i => e i) φ p) = originalAttachment B φ p :=
    he p.1 (φ p.1 p.2)
  exact ⟨e, he, adjunctionHomeomorph core _ core _ (Equiv.refl _) (Homeomorph.refl _)
    G.reconstruction (fun _ => rfl) commutes, fun _ => rfl, fun _ => rfl⟩
/-- A change of coordinates on a boundary torus. The second generating circle acquires one
turn in the first coordinate. -/
def shear : Torus ≃ₜ Torus where
  toFun t := (t.1 * t.2, t.2)
  invFun t := (t.1 / t.2, t.2)
  left_inv t := by simp
  right_inv t := by simp
  continuous_toFun := (continuous_fst.mul continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.div' continuous_snd).prodMk continuous_snd

/-- The changed attaching map runs once around each coordinate on the physical boundary. -/
theorem shear_second_loop (z : Circle) : shear (1,z) = (z,z) := by
  simp [shear]

/-- The shear changes (m,n) to (m+n,n) on the actual fundamental group of the torus. -/
theorem shear_winding (p : FundamentalGroup Torus (1, 1)) :
    let image := FundamentalGroup.mapOfEq (shear : C(Torus, Torus))
      (by change ((1 : Circle) * 1, (1 : Circle)) = (1,1); simp) p
    (GC.Topology.torusFundamentalGroup image).1.toAdd =
      (GC.Topology.torusFundamentalGroup p).1.toAdd + (GC.Topology.torusFundamentalGroup p).2.toAdd ∧
    (GC.Topology.torusFundamentalGroup image).2.toAdd =
      (GC.Topology.torusFundamentalGroup p).2.toAdd := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
  have he : (shear : C(Torus, Torus)) = Circle.matrixContinuousMap A := by
    ext t : 1
    simp [shear, Circle.matrixContinuousMap, Circle.matrixMap, A]
  dsimp only
  simp_rw [he]
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp (GC.Topology.torusFundamentalGroup_map_matrix A p)
  exact ⟨by simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
    congrArg Multiplicative.toAdd h₁, by
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg Multiplicative.toAdd h₂⟩

/-- Precomposing the cusp parametrization by the shear composes the unique graph correction by
the same shear. The physical boundary points are preserved under that precise change. -/
theorem shear_marking {X : Type*} [TopologicalSpace X] (a b : Torus → X)
    (hb : Injective b) (e : Torus ≃ₜ Torus) (h : ∀ t, b (e t) = a t) :
    ∃! e' : Torus ≃ₜ Torus, ∀ t, b (e' t) = a (shear t) := by
  exact ⟨shear.trans e, fun t => h (shear t), fun f hf =>
    Homeomorph.ext fun t => hb ((hf t).trans (h (shear t)).symm)⟩

#print axioms unique_reparametrization
#print axioms unique_boundary_labels
#print axioms labelled_boundary_gluing
#print axioms boundary_change_regularity
#print axioms labelled_boundary_diffeomorphism
#print axioms regluing_homeomorphism
#print axioms shear_second_loop
#print axioms shear_winding
#print axioms shear_marking

end RicciFlow.Geometrization.CollapseBoundary
