/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Set.UnionLift

/-!
# Gluing spatially differentiable families over a joint open cover

The parameter space has only a topology. Local representatives agree as actual
functions on overlaps in `P × E`. Mathlib's `Set.liftCover` constructs the global
function, whose actual spatial derivatives agree locally with those of each
representative. Joint openness supplies the necessary spatial neighborhoods;
no countability, local finiteness or regularity in the parameter is required.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Set

variable {𝕜 P E F ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {S : ι → Set (P × E)} {f : ι → P → E → F}
  (hS : ∀ i, IsOpen (S i))
  (hf : ∀ i j q, q ∈ S i → q ∈ S j → f i q.1 q.2 = f j q.1 q.2)
  (hcover : ⋃ i, S i = univ)

include hS

omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
private theorem liftCover_eventuallyEq {i : ι} {p : P} {x : E} (hx : (p, x) ∈ S i) :
    (fun y => liftCover S (fun j q => f j q.1.1 q.1.2) hf hcover (p, y))
      =ᶠ[𝓝 x] f i p := by
  have ho : IsOpen {y | (p, y) ∈ S i} :=
    (hS i).preimage (continuous_const.prodMk continuous_id)
  filter_upwards [ho.mem_nhds hx] with y hy
  exact liftCover_of_mem hy

/-- Every actual spatial derivative of a glued function equals the corresponding
local derivative inside an open patch. This germ statement requires no
prior differentiability hypothesis on any representative. -/
theorem iteratedFDeriv_liftCover_eq (n : ℕ) {i : ι} {p : P} {x : E}
    (hx : (p, x) ∈ S i) :
    iteratedFDeriv 𝕜 n
      (fun y => liftCover S (fun j q => f j q.1.1 q.1.2) hf hcover (p, y)) x =
      iteratedFDeriv 𝕜 n (f i p) x := by
  exact ((liftCover_eventuallyEq hS hf hcover hx).iteratedFDeriv 𝕜 n).eq_of_nhds

/-- Spatial `C^n` regularity on an arbitrary joint open cover produces global
`C^n` slices, including finite orders and continuous slices at order zero. -/
theorem contDiff_liftCover {n : ℕ∞}
    (hs : ∀ i q, q ∈ S i → ContDiffAt 𝕜 n (f i q.1) q.2) (p : P) :
    ContDiff 𝕜 n
      (fun x => liftCover S (fun j q => f j q.1.1 q.1.2) hf hcover (p, x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨i, hi⟩ : ∃ i, (p, x) ∈ S i := by
    simp only [← mem_iUnion, hcover, mem_univ]
  exact (hs i (p, x) hi).congr_of_eventuallyEq (liftCover_eventuallyEq hS hf hcover hi)

/-- Joint continuity of local spatial derivatives glues to joint continuity of
the actual derivatives of the global family. The parameter remains merely
topological, and the statement can be applied separately at each order. -/
theorem continuous_iteratedFDeriv_liftCover (n : ℕ)
    (hj : ∀ i, ContinuousOn (fun q : P × E => iteratedFDeriv 𝕜 n (f i q.1) q.2) (S i)) :
    Continuous (fun q : P × E => iteratedFDeriv 𝕜 n
      (fun x => liftCover S (fun j z => f j z.1.1 z.1.2) hf hcover (q.1, x)) q.2) := by
  apply continuous_of_cover_nhds (s := S)
  · intro q
    obtain ⟨i, hi⟩ : ∃ i, q ∈ S i := by
      simp only [← mem_iUnion, hcover, mem_univ]
    exact ⟨i, (hS i).mem_nhds hi⟩
  · intro i
    apply (hj i).congr
    intro q hq
    exact iteratedFDeriv_liftCover_eq hS hf hcover n hq

end Set
