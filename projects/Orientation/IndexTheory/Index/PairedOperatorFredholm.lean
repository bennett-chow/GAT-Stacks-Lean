import IndexTheory.Index.CompactErrorEstimate
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.DenseEmbedding

/-!
# Formal adjoint pairs with different Sobolev domains

The formal pair `Dplus : Hplus1 → Hminus0`, `Dminus : Hminus1 → Hplus0`
uses continuous inclusions into the two `L²` spaces. It is not the bounded
Hilbert adjoint of `Dplus`, whose codomain would be `Hplus1`.

We prove the actual cokernel/kernel comparison from the integration-by-parts
identity, density and injectivity of the inclusions, and weak adjoint-kernel
regularity. Geometry must supply those inputs. Combined compact-error estimates
then produce Fredholmness without assuming an index theorem or a parametrix.
-/

noncomputable section
namespace IndexTheory.Index

open Set Topology
open scoped InnerProductSpace NNReal

section Pair

variable {𝕜 Hplus1 Hminus1 Hplus0 Hminus0 : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Hplus1] [NormedSpace 𝕜 Hplus1]
  [NormedAddCommGroup Hminus1] [NormedSpace 𝕜 Hminus1]
  [NormedAddCommGroup Hplus0] [InnerProductSpace 𝕜 Hplus0]
  [NormedAddCommGroup Hminus0] [InnerProductSpace 𝕜 Hminus0]

/-- A weakly annihilating vector with Sobolev regularity is in the opposite
actual kernel, using the formal pairing and density of the test domain. -/
theorem mem_ker_of_formal_pairing_annihilator
    (Dplus : Hplus1 →L[𝕜] Hminus0) (Dminus : Hminus1 →L[𝕜] Hplus0)
    (ιplus : Hplus1 →L[𝕜] Hplus0) (ιminus : Hminus1 →L[𝕜] Hminus0)
    (hdense : DenseRange ιplus)
    (hpair : ∀ u v, ⟪Dplus u, ιminus v⟫_𝕜 = ⟪ιplus u, Dminus v⟫_𝕜)
    (v : Hminus1) (horth : ιminus v ∈ Dplus.rangeᗮ) : v ∈ Dminus.ker := by
  have hzero : ∀ u, ⟪ιplus u, Dminus v⟫_𝕜 = 0 := by
    intro u
    rw [← hpair]
    exact horth (Dplus u) ⟨u, rfl⟩
  have hall : ∀ w : Hplus0, ⟪w, Dminus v⟫_𝕜 = 0 := by
    intro w
    exact hdense.induction_on w
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hzero
  exact inner_self_eq_zero.mp (hall (Dminus v))

/-- The opposite kernel maps into the actual orthogonal complement of the
range. This is the formal Green pairing, with both Sobolev inclusions explicit. -/
def formalPairingKernelToRangeOrthogonal
    (Dplus : Hplus1 →L[𝕜] Hminus0) (Dminus : Hminus1 →L[𝕜] Hplus0)
    (ιplus : Hplus1 →L[𝕜] Hplus0) (ιminus : Hminus1 →L[𝕜] Hminus0)
    (hpair : ∀ u v, ⟪Dplus u, ιminus v⟫_𝕜 = ⟪ιplus u, Dminus v⟫_𝕜) :
    Dminus.ker →ₗ[𝕜] Dplus.rangeᗮ :=
  (ιminus.toLinearMap.comp Dminus.ker.subtype).codRestrict Dplus.rangeᗮ (by
    intro v y hy
    obtain ⟨u, rfl⟩ := hy
    change ⟪Dplus u, ιminus (v : Hminus1)⟫_𝕜 = 0
    rw [hpair, show Dminus (v : Hminus1) = 0 from v.property, inner_zero_right])

/-- Weak adjoint-kernel regularity and injective inclusion identify the
opposite kernel with the range orthogonal complement. `hregularity` only asks
for Sobolev membership; the differential equation follows from density. -/
def formalPairingKernelEquivRangeOrthogonal
    (Dplus : Hplus1 →L[𝕜] Hminus0) (Dminus : Hminus1 →L[𝕜] Hplus0)
    (ιplus : Hplus1 →L[𝕜] Hplus0) (ιminus : Hminus1 →L[𝕜] Hminus0)
    (hdense : DenseRange ιplus) (hinjective : Function.Injective ιminus)
    (hpair : ∀ u v, ⟪Dplus u, ιminus v⟫_𝕜 = ⟪ιplus u, Dminus v⟫_𝕜)
    (hregularity : ∀ y : Hminus0, y ∈ Dplus.rangeᗮ → ∃ v, ιminus v = y) :
    Dminus.ker ≃ₗ[𝕜] Dplus.rangeᗮ :=
  LinearEquiv.ofBijective
    (formalPairingKernelToRangeOrthogonal Dplus Dminus ιplus ιminus hpair) (by
      constructor
      · intro v w hvw
        apply Subtype.ext
        exact hinjective (congrArg Subtype.val hvw)
      · intro y
        obtain ⟨v, hv⟩ := hregularity (y : Hminus0) y.property
        have horth : ιminus v ∈ Dplus.rangeᗮ := hv ▸ y.property
        refine ⟨⟨v, mem_ker_of_formal_pairing_annihilator
          Dplus Dminus ιplus ιminus hdense hpair v horth⟩, ?_⟩
        exact Subtype.ext hv)

/-- The actual algebraic cokernel of the positive operator is isomorphic to
the opposite kernel. Closed range supplies the quotient/orthogonal comparison. -/
def formalPairingCokerEquivKernel [CompleteSpace Hminus0]
    (Dplus : Hplus1 →L[𝕜] Hminus0) (Dminus : Hminus1 →L[𝕜] Hplus0)
    (ιplus : Hplus1 →L[𝕜] Hplus0) (ιminus : Hminus1 →L[𝕜] Hminus0)
    (hclosed : IsClosed (Dplus.range : Set Hminus0))
    (hdense : DenseRange ιplus) (hinjective : Function.Injective ιminus)
    (hpair : ∀ u v, ⟪Dplus u, ιminus v⟫_𝕜 = ⟪ιplus u, Dminus v⟫_𝕜)
    (hregularity : ∀ y : Hminus0, y ∈ Dplus.rangeᗮ → ∃ v, ιminus v = y) :
    (Hminus0 ⧸ Dplus.range) ≃ₗ[𝕜] Dminus.ker := by
  let : CompleteSpace Dplus.range := hclosed.completeSpace_coe
  exact Dplus.range.quotientEquivOrthogonal.toLinearEquiv.trans
    (formalPairingKernelEquivRangeOrthogonal Dplus Dminus ιplus ιminus
      hdense hinjective hpair hregularity).symm

/-- The independent Fredholm index, defined by actual kernel and cokernel,
is the difference of the two formal-pair kernel dimensions. -/
theorem index_eq_kernel_difference_of_formal_pairing [CompleteSpace Hminus0]
    (Dplus : Hplus1 →L[𝕜] Hminus0) (Dminus : Hminus1 →L[𝕜] Hplus0)
    (ιplus : Hplus1 →L[𝕜] Hplus0) (ιminus : Hminus1 →L[𝕜] Hminus0)
    (hFredholm : ContinuousLinearMap.IsFredholm Dplus)
    (hdense : DenseRange ιplus) (hinjective : Function.Injective ιminus)
    (hpair : ∀ u v, ⟪Dplus u, ιminus v⟫_𝕜 = ⟪ιplus u, Dminus v⟫_𝕜)
    (hregularity : ∀ y : Hminus0, y ∈ Dplus.rangeᗮ → ∃ v, ιminus v = y) :
    Dplus.toLinearMap.index = (Module.finrank 𝕜 Dplus.ker : ℤ) -
      (Module.finrank 𝕜 Dminus.ker : ℤ) := by
  rw [LinearMap.index_eq_finrank_sub,
    (formalPairingCokerEquivKernel Dplus Dminus ιplus ιminus hFredholm.isClosed_range
      hdense hinjective hpair hregularity).finrank_eq]

end Pair

section Fredholm

variable {𝕜 Hplus1 Hminus1 Hplus0 Hminus0 : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Hplus1] [InnerProductSpace 𝕜 Hplus1] [CompleteSpace Hplus1]
  [NormedAddCommGroup Hminus1] [NormedSpace 𝕜 Hminus1] [CompleteSpace Hminus1]
  [NormedAddCommGroup Hplus0] [InnerProductSpace 𝕜 Hplus0]
  [NormedAddCommGroup Hminus0] [InnerProductSpace 𝕜 Hminus0] [CompleteSpace Hminus0]

/-- Rellich compactness, the two first-order estimates, integration by parts,
and weak adjoint-kernel regularity produce Fredholmness of the actual positive
operator. None of these inputs asserts its finite cokernel or its index. -/
theorem isFredholm_of_formal_pairing_compact_error
    (Dplus : Hplus1 →L[𝕜] Hminus0) (Dminus : Hminus1 →L[𝕜] Hplus0)
    (ιplus : Hplus1 →L[𝕜] Hplus0) (ιminus : Hminus1 →L[𝕜] Hminus0)
    (hcompactPlus : IsCompactOperator ιplus) (hcompactMinus : IsCompactOperator ιminus)
    (Cplus Cminus : ℝ≥0)
    (hboundPlus : ∀ u, ‖u‖ ≤ Cplus * (‖Dplus u‖ + ‖ιplus u‖))
    (hboundMinus : ∀ v, ‖v‖ ≤ Cminus * (‖Dminus v‖ + ‖ιminus v‖))
    (hdense : DenseRange ιplus) (hinjective : Function.Injective ιminus)
    (hpair : ∀ u v, ⟪Dplus u, ιminus v⟫_𝕜 = ⟪ιplus u, Dminus v⟫_𝕜)
    (hregularity : ∀ y : Hminus0, y ∈ Dplus.rangeᗮ → ∃ v, ιminus v = y) :
    ContinuousLinearMap.IsFredholm Dplus := by
  have hclosed := isClosed_range_of_compact_error Dplus ιplus hcompactPlus Cplus hboundPlus
  let : FiniteDimensional 𝕜 Dminus.ker :=
    finiteDimensional_ker_of_compact_error Dminus ιminus hcompactMinus Cminus hboundMinus
  let : FiniteDimensional 𝕜 (Hminus0 ⧸ Dplus.range) :=
    (formalPairingCokerEquivKernel Dplus Dminus ιplus ιminus hclosed
      hdense hinjective hpair hregularity).symm.finiteDimensional
  exact isFredholm_of_compact_error_of_finite_coker
    Dplus ιplus hcompactPlus Cplus hboundPlus

end Fredholm

end IndexTheory.Index
