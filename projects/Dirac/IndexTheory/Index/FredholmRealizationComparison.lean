import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Comparing two genuine Fredholm realizations

The stronger and weaker domains/codomains are related by actual bounded
injections and an intertwining equation. Inhomogeneous regularity says that a
weak-domain solution whose right side belongs to the stronger target actually
belongs to the stronger domain. Density of the stronger target, together with
the finite-dimensional weak cokernel, then proves surjectivity on cokernels.

Both the kernel and the ACTUAL quotient cokernel are identified. The stronger
realization is proved Fredholm on Banach spaces, with the same analytic index.
The intended geometric example is W^{4,6}→W^{3,6} versus H¹→L² for the same
finite-Sobolev Dirac coefficients. No elliptic regularity is proved here.
-/

noncomputable section
namespace IndexTheory.Index.RealizationComparison

open ContinuousLinearMap Topology

variable {𝕜 Es Fs Eh Fh : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Es] [NormedSpace 𝕜 Es]
  [NormedAddCommGroup Fs] [NormedSpace 𝕜 Fs]
  [NormedAddCommGroup Eh] [NormedSpace 𝕜 Eh]
  [NormedAddCommGroup Fh] [NormedSpace 𝕜 Fh]

variable (Ds : Es →L[𝕜] Fs) (Dh : Eh →L[𝕜] Fh)
  (jE : Es →L[𝕜] Eh) (jF : Fs →L[𝕜] Fh)
  (hcomm : ∀ x, Dh (jE x) = jF (Ds x))

/-- The actual injection on kernels supplied by the commuting square. -/
def kernelMap : Ds.ker →ₗ[𝕜] Dh.ker :=
  (jE.toLinearMap.comp Ds.ker.subtype).codRestrict Dh.ker (by
    intro x
    change Dh (jE x) = 0
    rw [hcomm, show Ds x = 0 from x.property, map_zero])

@[simp] theorem kernelMap_apply (x : Ds.ker) :
    (kernelMap Ds Dh jE jF hcomm x : Eh) = jE (x : Es) := rfl

/-- Inhomogeneous regularity includes the zero-right-side regularity needed
for every weak kernel vector. The target injection identifies the equation. -/
theorem kernelMap_bijective (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range) :
    Function.Bijective (kernelMap Ds Dh jE jF hcomm) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply hjE
    exact congrArg Subtype.val h
  · intro x
    obtain ⟨v, hv⟩ := hreg x 0 (by rw [map_zero]; exact x.property)
    change jE v = (x : Eh) at hv
    have hDs : Ds v = 0 := by
      apply hjF
      rw [map_zero, ← hcomm, hv]
      exact x.property
    exact ⟨⟨v, hDs⟩, Subtype.ext hv⟩

/-- The actual strong-to-weak kernel equivalence. -/
def kernelEquiv (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range) :
    Ds.ker ≃ₗ[𝕜] Dh.ker :=
  LinearEquiv.ofBijective (kernelMap Ds Dh jE jF hcomm)
    (kernelMap_bijective Ds Dh jE jF hcomm hjE hjF hreg)

include hcomm in
/-- Inhomogeneous regularity identifies the actual stronger range as a
closed-subspace inverse image, not merely its closure. -/
theorem range_eq_comap (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range) :
    Ds.range = Dh.range.comap jF.toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨jE x, hcomm x⟩
  · rintro ⟨x, hx⟩
    change Dh x = jF y at hx
    obtain ⟨v, hv⟩ := hreg x y hx
    change jE v = x at hv
    refine ⟨v, hjF ?_⟩
    change jF (Ds v) = jF y
    rw [← hcomm, hv]
    exact hx

/-- The strong target maps to the actual weak quotient cokernel. -/
def targetToCoker : Fs →ₗ[𝕜] Fh ⧸ Dh.range := Dh.range.mkQ.comp jF.toLinearMap

include hcomm in
theorem ker_targetToCoker (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range) :
    (targetToCoker Dh jF).ker = Ds.range := by
  rw [range_eq_comap Ds Dh jE jF hcomm hjF hreg]
  ext y
  exact Submodule.Quotient.mk_eq_zero Dh.range

/-- Density of the stronger target is enough for surjectivity on the actual
finite-dimensional weak cokernel. No surjectivity of jF is required. -/
theorem targetToCoker_surjective (hDh : Dh.IsFredholm) (hdense : DenseRange jF) :
    Function.Surjective (targetToCoker Dh jF) := by
  let : IsClosed (Dh.range : Set Fh) := hDh.isClosed_range
  let : FiniteDimensional 𝕜 (Fh ⧸ Dh.range) := hDh.finite_coker
  let q : Fh →L[𝕜] Fh ⧸ Dh.range := Dh.range.mkQL
  have hq : Function.Surjective q := Dh.range.mkQ_surjective
  have hd : DenseRange (q.comp jF) := hq.denseRange.comp hdense q.continuous
  have hc : IsClosed ((q.comp jF).range : Set (Fh ⧸ Dh.range)) :=
    (q.comp jF).range.closed_of_finiteDimensional
  change IsClosed (Set.range (q.comp jF)) at hc
  have htop : (q.comp jF).range = ⊤ := by
    apply SetLike.coe_injective
    change Set.range (q.comp jF) = Set.univ
    rw [← hc.closure_eq]
    exact hd.closure_range
  exact LinearMap.range_eq_top.mp htop

/-- The actual quotient cokernels agree, through the supplied target inclusion. -/
def cokerEquiv (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) :
    (Fs ⧸ Ds.range) ≃ₗ[𝕜] Fh ⧸ Dh.range :=
  (Submodule.quotEquivOfEq _ _ (ker_targetToCoker Ds Dh jE jF hcomm hjF hreg).symm).trans
    ((targetToCoker Dh jF).quotKerEquivOfSurjective
      (targetToCoker_surjective Dh jF hDh hdense))

@[simp] theorem cokerEquiv_apply_mk (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) (y : Fs) :
    cokerEquiv Ds Dh jE jF hcomm hjF hreg hDh hdense (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (jF y) := rfl

include hcomm in
/-- Full Fredholmness of the stronger Banach realization follows from the
actual weak realization, intertwining, density and inhomogeneous regularity. -/
theorem isFredholm [CompleteSpace Es] [CompleteSpace Fs]
    (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) : Ds.IsFredholm := by
  have hclosed : IsClosed (Ds.range : Set Fs) := by
    rw [range_eq_comap Ds Dh jE jF hcomm hjF hreg]
    exact hDh.isClosed_range.preimage jF.continuous
  let : CompleteSpace Ds.range := hclosed.completeSpace_coe
  let : FiniteDimensional 𝕜 Dh.ker := hDh.finite_ker
  let : FiniteDimensional 𝕜 (Fh ⧸ Dh.range) := hDh.finite_coker
  let : FiniteDimensional 𝕜 Ds.ker :=
    (kernelEquiv Ds Dh jE jF hcomm hjE hjF hreg).symm.finiteDimensional
  let : FiniteDimensional 𝕜 (Fs ⧸ Ds.range) :=
    (cokerEquiv Ds Dh jE jF hcomm hjF hreg hDh hdense).symm.finiteDimensional
  refine ⟨?_, hclosed, inferInstance, inferInstance,
    Submodule.ClosedComplemented.of_finiteDimensional Ds.ker⟩
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact Ds.rangeRestrict.isQuotientMap Ds.toLinearMap.surjective_rangeRestrict

include hcomm in
/-- Both actual dimensions, and consequently the analytic indices, agree. -/
theorem index_eq (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) :
    Ds.toLinearMap.index = Dh.toLinearMap.index := by
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (kernelEquiv Ds Dh jE jF hcomm hjE hjF hreg).finrank_eq,
    (cokerEquiv Ds Dh jE jF hcomm hjF hreg hDh hdense).finrank_eq]

end IndexTheory.Index.RealizationComparison
