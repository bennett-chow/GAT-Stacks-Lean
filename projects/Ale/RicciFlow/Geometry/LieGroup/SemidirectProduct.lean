/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import DifferentialGeometry.Topology.Handle.Manifold

/-! # Smooth semidirect products

The canonical algebraic semidirect product is given the product topology and
smooth structure. A jointly smooth action by actual group automorphisms then
makes it an actual Lie group, diffeomorphic to the product of its factors.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Handle

namespace SemidirectProduct
variable {N G : Type*} [Group N] [Group G] (ρ : G →* MulAut N)
  [TopologicalSpace N] [TopologicalSpace G]

instance instTopologicalSpace : TopologicalSpace (N ⋊[ρ] G) :=
  TopologicalSpace.induced (equivProd (φ := ρ)) inferInstance

/-- The underlying topology of a semidirect product is exactly the product topology. -/
def homeomorphProd : (N ⋊[ρ] G) ≃ₜ N × G :=
  (equivProd (φ := ρ)).toHomeomorphOfIsInducing ⟨rfl⟩

@[simp] theorem homeomorphProd_apply (x : N ⋊[ρ] G) :
    homeomorphProd ρ x = (x.left, x.right) := rfl

@[simp] theorem homeomorphProd_symm_apply (x : N × G) :
    (homeomorphProd ρ).symm x = ⟨x.1, x.2⟩ := rfl

instance instT2Space [T2Space N] [T2Space G] : T2Space (N ⋊[ρ] G) :=
  (homeomorphProd ρ).isEmbedding.t2Space

instance instContractibleSpace [ContractibleSpace N] [ContractibleSpace G] :
    ContractibleSpace (N ⋊[ρ] G) := (homeomorphProd ρ).contractibleSpace

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [ChartedSpace H N] [ChartedSpace H' G]

instance instChartedSpace : ChartedSpace (ModelProd H H') (N ⋊[ρ] G) :=
  chartedSpaceOfHomeomorph (homeomorphProd ρ)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
  {n : ℕ∞ω} [IsManifold I n N] [IsManifold J n G]

instance instIsManifold : IsManifold (I.prod J) n (N ⋊[ρ] G) :=
  isManifoldOfHomeomorph (I.prod J) (homeomorphProd ρ)

/-- The product-coordinate equivalence of the canonical semidirect product is
an actual diffeomorphism. It is generally not a group homomorphism. -/
def diffeomorphProd : (N ⋊[ρ] G) ≃ₘ^n⟮I.prod J, I.prod J⟯ N × G where
  toEquiv := equivProd
  contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
    (homeomorphProd ρ) (I.prod J) n
  contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
    (homeomorphProd ρ) (I.prod J) n

/-- Smoothness of the left coordinate projection. -/
theorem contMDiff_left : ContMDiff (I.prod J) I n (left : N ⋊[ρ] G → N) :=
  contMDiff_fst.comp (diffeomorphProd ρ I J).contMDiff

/-- Smoothness of the right coordinate projection. -/
theorem contMDiff_right : ContMDiff (I.prod J) J n (right : N ⋊[ρ] G → G) :=
  contMDiff_snd.comp (diffeomorphProd ρ I J).contMDiff

omit [IsManifold I n N] [IsManifold J n G] in
/-- A jointly smooth action by actual group automorphisms produces the smooth
multiplication and inverse of the canonical semidirect product. -/
theorem lieGroup_of_contMDiff [LieGroup I n N] [LieGroup J n G]
    (hρ : ContMDiff (J.prod I) I n (fun p : G × N => ρ p.1 p.2)) :
    LieGroup (I.prod J) n (N ⋊[ρ] G) where
  contMDiff_mul := by
    have hL := contMDiff_left ρ I J (n := n)
    have hR := contMDiff_right ρ I J (n := n)
    have hNL := (hL.comp contMDiff_fst).mul
      (hρ.comp ((hR.comp contMDiff_fst).prodMk (hL.comp contMDiff_snd)))
    have hGR := (hR.comp contMDiff_fst).mul (hR.comp contMDiff_snd)
    exact (diffeomorphProd ρ I J).symm.contMDiff.comp (hNL.prodMk hGR)
  contMDiff_inv := by
    have hL := contMDiff_left ρ I J (n := n)
    have hR := contMDiff_right ρ I J (n := n)
    exact (diffeomorphProd ρ I J).symm.contMDiff.comp
      ((hρ.comp (hR.inv.prodMk hL.inv)).prodMk hR.inv)

/-- The canonical inclusion of the normal factor is smooth. -/
theorem contMDiff_inl : ContMDiff I (I.prod J) n (inl : N → N ⋊[ρ] G) :=
  (diffeomorphProd ρ I J).symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The canonical inclusion of the acting factor is smooth. -/
theorem contMDiff_inr : ContMDiff J (I.prod J) n (inr : G → N ⋊[ρ] G) :=
  (diffeomorphProd ρ I J).symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

end SemidirectProduct
