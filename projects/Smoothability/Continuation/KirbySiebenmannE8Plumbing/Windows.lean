import Continuation.KirbySiebenmannE8Plumbing.Disk

/-! Disjoint full-fiber plumbing windows in the compact geometric vertex block. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer

/-- The affine base disks are centered at i/8 with common radius 1/32. -/
def baseCoord (i : Fin 8) (u : ℂ) : ℂ := (4 * (i.val : ℂ) + u) / 32

private theorem norm_baseCoord_le (i : Fin 8) (u : UnitDisk) : ‖baseCoord i u‖ ≤ 1 := by
  have hi : (i.val : ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
  have hu := mem_closedBall_zero_iff.mp u.property
  have hh := norm_add_le (4 * (i.val : ℂ)) (u : ℂ)
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hh
  rw [baseCoord, norm_div, Complex.norm_ofNat]
  linarith

private theorem baseCoord_inj {i j : Fin 8} {u v : UnitDisk}
    (h : baseCoord i u = baseCoord j v) : i = j ∧ u = v := by
  have h' : 4 * (i.val : ℂ) + u = 4 * (j.val : ℂ) + v :=
    (div_left_inj' (by norm_num : (32 : ℂ) ≠ 0)).mp h
  have hre := congrArg Complex.re h'
  simp at hre
  have hu := abs_le.mp ((Complex.abs_re_le_norm (u : ℂ)).trans
    (mem_closedBall_zero_iff.mp u.property))
  have hv := abs_le.mp ((Complex.abs_re_le_norm (v : ℂ)).trans
    (mem_closedBall_zero_iff.mp v.property))
  have hij : i = j := by
    apply Fin.ext
    apply le_antisymm <;> by_contra! hh
    · have hh' : (j.val : ℝ) + 1 ≤ i.val := by
        exact_mod_cast (show j.val + 1 ≤ i.val from hh)
      linarith
    · have hh' : (i.val : ℝ) + 1 ≤ j.val := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hh)
      linarith
  subst j
  exact ⟨rfl, Subtype.ext (add_left_cancel h')⟩

/-- In the first genuine chart of the vertex block use the whole fiber disk over
the small base disk indexed by the other end of an incident graph edge. -/
def window (i : Fin 8) : C(UnitDisk × UnitDisk, DiskBundle) where
  toFun z := ⟨OpenGluing.left resolutionTransition (z.2, baseCoord i z.1),
    Or.inl ⟨_, ⟨z.2.property, mem_closedBall_zero_iff.mpr (norm_baseCoord_le i z.1)⟩, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (OpenGluing.left resolutionTransition).continuous.comp
    change Continuous (fun z : UnitDisk × UnitDisk => ((z.2 : ℂ), (4 * (i.val : ℂ) + z.1) / 32))
    fun_prop

/-- Plumbing windows at distinct ports are disjoint, and both coordinates are recovered
from their image in the actual resolution when the port agrees. -/
theorem window_eq_iff {i j : Fin 8} {x y : UnitDisk × UnitDisk} :
    window i x = window j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    have hh := (OpenGluing.isOpenEmbedding_left resolutionTransition).injective
      (congrArg Subtype.val h)
    have hb := baseCoord_inj (congrArg Prod.snd hh)
    exact ⟨hb.1, Prod.ext hb.2 (Subtype.ext (congrArg Prod.fst hh))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The actual zero section in the window is exactly its zero-fiber axis. -/
theorem window_on_zeroSection_iff (i : Fin 8) (z : UnitDisk × UnitDisk) :
    window i z ∈ range zeroSection ↔ (z.2 : ℂ) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have he : resolutionMap (resolutionZeroSection p) = coneVertex :=
      (exceptionalProjectiveLineHomeomorph.symm p).property
    have h := congrArg (fun x : DiskBundle => resolutionMap x.val) hp
    exact (resolutionMapLeft_eq_vertex_iff _).mp
      ((resolutionMap_left _).symm.trans (h.symm.trans he))
  · intro h
    refine ⟨projectiveLineLeft (baseCoord i z.1), Subtype.ext ?_⟩
    change resolutionZeroSection _ = OpenGluing.left resolutionTransition (_, _)
    rw [resolutionZeroSection_left, h]

end Smoothability.EightPlumbing
