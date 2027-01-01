import Continuation.KirbySiebenmannE8Plumbing.Quotient

/-! The geometric E₈ plumbing is compact Hausdorff, with its blocks and core curves embedded. -/
noncomputable section
open Set Topology
namespace Smoothability.EightPlumbing
open Kummer TauCeti

private theorem t2Space_quotient_closed_relation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Setoid X) (hs : IsClosed {p : X × X | s p.1 p.2}) : T2Space (Quotient s) := by
  let q := Quotient.mk s
  let R : Set (X × X) := {p | s p.1 p.2}
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hp : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, ?_, ?_⟩
    · intro A hA
      apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
      have he : q ⁻¹' (q '' A) = Prod.snd '' ((Prod.fst ⁻¹' A) ∩ R) := by
        ext x
        constructor
        · rintro ⟨y, hy, h⟩
          exact ⟨(y, x), ⟨hy, Quotient.exact h⟩, rfl⟩
        · rintro ⟨⟨y, x⟩, ⟨hy, h⟩, rfl⟩
          exact ⟨y, hy, Quotient.sound h⟩
      rw [he]
      exact isClosedMap_snd_of_compactSpace _ ((hA.preimage continuous_fst).inter hs)
    · intro u
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      have he : q ⁻¹' {q x} = (fun a : X => (a, x)) ⁻¹' R := by
        ext a
        exact Quotient.eq
      rw [he]
      exact (hs.preimage (continuous_id.prodMk continuous_const)).isCompact
  have he : Prod.map q q '' R = diagonal (Quotient s) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, h, hh⟩
      exact (congrArg Prod.fst hh).symm.trans ((Quotient.sound h).trans (congrArg Prod.snd hh))
    · intro h
      change u = v at h
      subst v
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      exact ⟨(x, x), s.refl x, rfl⟩
  exact t2_iff_isClosed_diagonal.mpr (he ▸ (hp.prodMap hp).isClosedMap R hs)

private abbrev Edge := {e : Fin 8 × Fin 8 // e8Plumbing.toSimpleGraph.Adj e.1 e.2}

private def edgeGraph (e : Edge) : C(UnitDisk × UnitDisk, Blocks × Blocks) where
  toFun z := ((e.1.1, window e.1.2 z), (e.1.2, window e.1.1 z.swap))
  continuous_toFun := (continuous_const.prodMk (window _).continuous).prodMk
    (continuous_const.prodMk ((window _).continuous.comp continuous_swap))

instance : T2Space Plumbing := by
  apply t2Space_quotient_closed_relation plumbingSetoid
  have he : {p : Blocks × Blocks | plumbingSetoid p.1 p.2} =
      diagonal Blocks ∪ ⋃ e : Edge, range (edgeGraph e) := by
    ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
    constructor
    · rintro (h | ⟨h, z, hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.mpr ⟨⟨(i, j), h⟩, z,
          Prod.ext (Prod.ext rfl hx.symm) (Prod.ext rfl hy.symm)⟩)
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨e, z, hz⟩ := mem_iUnion.mp h
        rcases e with ⟨⟨a, b⟩, hab⟩
        have hpair : ((a, window b z), (b, window a z.swap)) =
            (((i, x), (j, y)) : Blocks × Blocks) := hz
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₂
        exact Or.inr ⟨hab, z, rfl, rfl⟩
  rw [he]
  exact isClosed_diagonal.union (isClosed_iUnion_of_finite fun e =>
    (isCompact_range (edgeGraph e).continuous).isClosed)

theorem isClosedEmbedding_block (i : Fin 8) : IsClosedEmbedding (block i) :=
  (block i).continuous.isClosedEmbedding (block_injective i)

theorem isClosedEmbedding_core (i : Fin 8) : IsClosedEmbedding (core i) := by
  apply (core i).continuous.isClosedEmbedding
  intro x y h
  exact zeroSection_injective (block_injective i h)

end Smoothability.EightPlumbing
