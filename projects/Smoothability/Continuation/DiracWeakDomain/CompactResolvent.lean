import Continuation.DiracWeakDomain.SelfAdjoint
import Smoothability.Topology.TangentSpinorH1Compact
import Mathlib.Analysis.Normed.Operator.Banach

/-! Compact nonreal resolvents of the same full Dirac operator. -/
noncomputable section
open Bundle TauCeti Set
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- The nonreal shifted original operator is bijective from its original H1 space. -/
theorem spinorH1Dirac_nonreal_shift_bijective (z : ℂ) (hz : z.im ≠ 0) :
    Function.Bijective (z • s.spinorH1ToL2 - s.spinorH1Dirac) := by
  have hb := s.spinorDiracL2_nonreal_shift_bijective z hz
  change Function.Bijective (fun u : s.SpinorH1 =>
    z • s.spinorH1ToL2 u - s.spinorH1Dirac u)
  constructor
  · intro u v huv
    have he : (⟨s.spinorH1ToL2 u, ⟨u, rfl⟩⟩ : s.spinorDiracL2.domain) =
        ⟨s.spinorH1ToL2 v, ⟨v, rfl⟩⟩ := hb.1 (by
      simpa only [s.spinorDiracL2_apply_h1] using huv)
    exact s.spinorH1ToL2_injective (congrArg Subtype.val he)
  · intro x
    obtain ⟨⟨y, u, hJu⟩, hy⟩ := hb.2 x
    change s.spinorH1ToL2 u = y at hJu
    subst y
    exact ⟨u, by simpa only [s.spinorDiracL2_apply_h1] using hy⟩

/-- The bounded inverse theorem constructs the inverse in the actual H1 norm. -/
def spinorDiracL2ShiftEquiv (z : ℂ) (hz : z.im ≠ 0) : s.SpinorH1 ≃L[ℂ] s.SpinorL2 :=
  ContinuousLinearEquiv.ofBijective (z • s.spinorH1ToL2 - s.spinorH1Dirac)
    (LinearMap.ker_eq_bot.mpr (s.spinorH1Dirac_nonreal_shift_bijective z hz).1)
    (LinearMap.range_eq_top.mpr (s.spinorH1Dirac_nonreal_shift_bijective z hz).2)

/-- The genuine full Dirac resolvent in the convention (z - D) inverse. -/
def spinorDiracL2Resolvent (z : ℂ) (hz : z.im ≠ 0) : s.SpinorL2 →L[ℂ] s.SpinorL2 :=
  s.spinorH1ToL2.comp (s.spinorDiracL2ShiftEquiv z hz).symm.toContinuousLinearMap

/-- Original Rellich compactness makes this actual nonreal resolvent compact. -/
theorem spinorDiracL2Resolvent_isCompactOperator (z : ℂ) (hz : z.im ≠ 0) :
    IsCompactOperator (s.spinorDiracL2Resolvent z hz) :=
  s.isCompactOperator_spinorH1ToL2.comp_clm _

/-- Applying the resolvent to the original shift recovers the original inclusion. -/
theorem spinorDiracL2Resolvent_shift (z : ℂ) (hz : z.im ≠ 0) (u : s.SpinorH1) :
    s.spinorDiracL2Resolvent z hz ((z • s.spinorH1ToL2 - s.spinorH1Dirac) u) =
      s.spinorH1ToL2 u := by
  change s.spinorH1ToL2 ((s.spinorDiracL2ShiftEquiv z hz).symm
    (s.spinorDiracL2ShiftEquiv z hz u)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The selected inverse solves the original nonreal shift for every original L2 vector. -/
theorem spinorDiracL2ShiftEquiv_symm_spec (z : ℂ) (hz : z.im ≠ 0) (f : s.SpinorL2) :
    z • s.spinorH1ToL2 ((s.spinorDiracL2ShiftEquiv z hz).symm f) -
      s.spinorH1Dirac ((s.spinorDiracL2ShiftEquiv z hz).symm f) = f :=
  (s.spinorDiracL2ShiftEquiv z hz).apply_symm_apply f
end Smoothability.TangentSpinLift
