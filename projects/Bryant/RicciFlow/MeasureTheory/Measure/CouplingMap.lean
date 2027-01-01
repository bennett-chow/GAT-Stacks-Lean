/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling

/-!
# Canonical maps of couplings

Coordinate swap, product pushforward, and diagonal pushforward preserve the
specified marginal equations. These apply to arbitrary measurable spaces.
-/

namespace MeasureTheory.Measure

/-- Swapping coordinates reverses a coupling. -/
theorem IsCoupling.swap
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {q : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hq : q.IsCoupling μ ν) : (q.map Prod.swap).IsCoupling ν μ := by
  constructor
  · simpa only [Measure.fst_map_swap] using hq.snd_eq
  · simpa only [Measure.snd_map_swap] using hq.fst_eq


/-- Push a coupling forward by one measurable map on each factor. -/
theorem IsCoupling.map
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {q : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hq : q.IsCoupling μ ν) {f : X → X'} {g : Y → Y'}
    (hf : Measurable f) (hg : Measurable g) :
    (q.map (Prod.map f g)).IsCoupling (μ.map f) (ν.map g) := by
  constructor
  · calc
      _ = q.map (f ∘ Prod.fst) :=
        Measure.fst_map_prodMk (hf.comp measurable_fst) (hg.comp measurable_snd)
      _ = q.fst.map f := (Measure.map_map hf measurable_fst).symm
      _ = μ.map f := by rw [hq.fst_eq]
  · calc
      _ = q.map (g ∘ Prod.snd) :=
        Measure.snd_map_prodMk (hf.comp measurable_fst) (hg.comp measurable_snd)
      _ = q.snd.map g := (Measure.map_map hg measurable_snd).symm
      _ = ν.map g := by rw [hq.snd_eq]


/-- The diagonal pushforward couples a measure to itself. -/
theorem isCoupling_diagonal
    {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (μ.map (fun x => (x,x))).IsCoupling μ μ := by
  constructor
  · exact (Measure.fst_map_prodMk measurable_id measurable_id).trans (Measure.map_id)
  · exact (Measure.snd_map_prodMk measurable_id measurable_id).trans (Measure.map_id)

end MeasureTheory.Measure
