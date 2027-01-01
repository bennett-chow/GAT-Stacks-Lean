import Continuation.KirbySiebenmannE8Plumbing.Windows
import TauCeti.LowDimTopology.Plumbing.E8

/-! The actual eight-block quotient, with precisely the bidisk swaps on the given Dynkin edges. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

abbrev Blocks := Fin 8 × DiskBundle

/-- Two distinct blocks identify a point only in the actual matching windows; the
identification interchanges complex base and fiber coordinates. -/
def Identifies (x y : Blocks) : Prop :=
  x = y ∨ e8Plumbing.toSimpleGraph.Adj x.1 y.1 ∧ ∃ z : UnitDisk × UnitDisk,
    x.2 = window y.1 z ∧ y.2 = window x.1 z.swap

def plumbingSetoid : Setoid Blocks where
  r := Identifies
  iseqv := {
    refl := fun x => Or.inl rfl
    symm := by
      rintro x y (rfl | ⟨h, z, hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h.symm, z.swap, hy, hx⟩
    trans := by
      rintro x y w (rfl | ⟨hedge, z, hx, hy⟩) (rfl | ⟨h, t, hy', hw⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h, t, hy', hw⟩
      · exact Or.inr ⟨hedge, z, hx, hy⟩
      · obtain ⟨hvertex, hparam⟩ := window_eq_iff.mp (hy.symm.trans hy')
        refine Or.inl (Prod.ext hvertex ?_)
        exact hx.trans ((congrArg (fun t => window y.1 t.swap) hparam).trans hw.symm) }

/-- The topological quotient of the eight compact geometric blocks by all seven swaps. -/
abbrev Plumbing := Quotient plumbingSetoid

/-- The inclusion of an actual compact vertex block in that quotient. -/
def block (i : Fin 8) : C(DiskBundle, Plumbing) :=
  ⟨fun x => Quotient.mk plumbingSetoid (i, x),
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩

theorem block_injective (i : Fin 8) : Function.Injective (block i) := by
  intro x y h
  rcases (show Identifies (i, x) (i, y) from Quotient.exact h) with h | ⟨h, _⟩
  · exact congrArg Prod.snd h
  · exact (h.ne rfl).elim

theorem block_eq_iff {i j : Fin 8} (hij : i ≠ j) (x y : DiskBundle) :
    block i x = block j y ↔ e8Plumbing.toSimpleGraph.Adj i j ∧
      ∃ z : UnitDisk × UnitDisk, x = window j z ∧ y = window i z.swap := by
  constructor
  · intro h
    exact (show Identifies (i, x) (j, y) from Quotient.exact h).resolve_left
      (fun he => hij (congrArg Prod.fst he))
  · intro h
    exact Quotient.sound (show Identifies (i, x) (j, y) from Or.inr h)

/-- The zero section of a vertex block as a true map into the quotient. -/
def core (i : Fin 8) : C(ProjectiveLine, Plumbing) := (block i).comp zeroSection

/-- A port center on the original projective-line zero section. -/
def center (j : Fin 8) : ProjectiveLine := projectiveLineLeft (baseCoord j 0)

private def origin : UnitDisk := ⟨0, by simp⟩

private theorem window_origin (i : Fin 8) :
    window i (origin, origin) = zeroSection (center i) := by
  apply Subtype.ext
  exact (resolutionZeroSection_left _).symm

theorem zeroSection_injective : Function.Injective zeroSection := by
  intro x y he
  have h : resolutionZeroSection x = resolutionZeroSection y :=
    congrArg (fun z : DiskBundle => z.val) he
  exact (show Function.LeftInverse resolutionBase resolutionZeroSection from
    resolutionBase_zeroSection).injective h

/-- Distinct zero sections meet once along each graph edge, at the prescribed two
centers, and are disjoint across every nonedge. -/
theorem core_eq_iff {i j : Fin 8} (hij : i ≠ j) (p q : ProjectiveLine) :
    core i p = core j q ↔ e8Plumbing.toSimpleGraph.Adj i j ∧ p = center j ∧ q = center i := by
  change block i (zeroSection p) = block j (zeroSection q) ↔ _
  rw [block_eq_iff hij]
  constructor
  · rintro ⟨h, z, hx, hy⟩
    have h₂ := (window_on_zeroSection_iff j z).mp ⟨p, hx⟩
    have h₁ := (window_on_zeroSection_iff i z.swap).mp ⟨q, hy⟩
    have hz : z = (origin, origin) := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    subst z
    exact ⟨h, zeroSection_injective (hx.trans (window_origin j)),
      zeroSection_injective (hy.trans (window_origin i))⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h, (origin, origin), (window_origin j).symm, (window_origin i).symm⟩

end Smoothability.EightPlumbing
