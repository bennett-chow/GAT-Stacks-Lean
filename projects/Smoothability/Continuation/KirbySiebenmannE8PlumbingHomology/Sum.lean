import Continuation.KirbySiebenmannE8PlumbingHomology.Tree
import Continuation.KirbySiebenmannE8PlumbingHomology.MayerVietoris

/-! Original core inclusions compute integral H₂ of the entire compact geometric plumbing. -/
noncomputable section
open Set Topology TopologicalSpace DifferentialGeometry.Topology
namespace Smoothability.EightPlumbing
open Kummer

private abbrev H₂ (X : Type) [TopologicalSpace X] := integralSingularHomology 2 X
private abbrev Hmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
  integralSingularHomologyMap 2 f

private def inside (i : Fin 8) : C(ProjectiveLine, enlargedBlock i) := (central i).comp zeroSection

private theorem inside_bijective (i : Fin 8) : Function.Bijective (Hmap (inside i)) := by
  change Function.Bijective (integralSingularHomologyMap 2 ((central i).comp zeroSection))
  rw [integralSingularHomologyMap_comp]
  exact (homologyMap_central_bijective i 2).comp (homologyMap_zeroSection_bijective 2)

private def coreInPrefix {n : ℕ} (h : n ≤ 8) (i : Fin n) : C(ProjectiveLine, initialBlocks n) :=
  ⟨fun p => ⟨core (i.castLE h) p, (mem_prefix n _).mpr
    ⟨i.castLE h, i.isLt, (inside (i.castLE h) p).property⟩⟩,
    (core (i.castLE h)).continuous.subtype_mk _⟩

private def stageSum {n : ℕ} (h : n ≤ 8) (c : Fin n → H₂ ProjectiveLine) : H₂ (initialBlocks n) :=
  ∑ i : Fin n, Hmap (coreInPrefix h i) (c i)

private theorem unique_coord {A : Type*} : Function.Bijective (fun c : Fin 1 → A => c 0) := by
  constructor
  · intro f g h
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h
  · exact fun x => ⟨fun _ => x, rfl⟩

private theorem snoc_bijective {A : Type*} (n : ℕ) : Function.Bijective
    (fun c : Fin (n + 1) → A => ((fun i : Fin n => c i.castSucc), c (Fin.last n))) := by
  constructor
  · intro f g h
    funext i
    exact Fin.lastCases (congrArg Prod.snd h) (fun k => congrFun (congrArg Prod.fst h) k) i
  · rintro ⟨g, x⟩
    refine ⟨Fin.lastCases (motive := fun _ : Fin (n + 1) => A) x g, Prod.ext ?_ ?_⟩
    · funext i
      exact Fin.lastCases_castSucc (motive := fun _ : Fin (n + 1) => A) (last := x) (cast := g) i
    · exact Fin.lastCases_last (motive := fun _ : Fin (n + 1) => A) (last := x) (cast := g)

private theorem stage_one : Function.Bijective (stageSum (n := 1) (by decide)) := by
  let e : enlargedBlock 0 ≃ₜ initialBlocks 1 := Homeomorph.setCongr
    (congrArg (fun U : Opens Plumbing => (U : Set Plumbing)) prefix_one.symm)
  let h := integralSingularHomologyHomotopyEquiv 2 e.toHomotopyEquiv
  have he : stageSum (n := 1) (by decide) = h ∘ (Hmap (inside 0)) ∘ (fun c => c 0) := by
    funext c
    rw [stageSum, Fin.sum_univ_one]
    change _ = ((Hmap (ContinuousMap.ofClass e)).comp (Hmap (inside 0))) (c 0)
    rw [← integralSingularHomologyMap_comp]
    rfl
  rw [he]
  exact h.bijective.comp ((inside_bijective 0).comp unique_coord)

private theorem stage_succ (n : ℕ) (hn : 0 < n) (h : n + 1 ≤ 8)
    (ih : Function.Bijective (stageSum (n := n) (by omega))) :
    Function.Bijective (stageSum (n := n + 1) h) := by
  let k : Fin 8 := ⟨n, by omega⟩
  have hU : initialBlocks n ≤ initialBlocks (n + 1) := (prefix_step k) ▸ le_sup_left
  have hV : enlargedBlock k ≤ initialBlocks (n + 1) := (prefix_step k) ▸ le_sup_right
  let f : C(initialBlocks n, initialBlocks (n + 1)) := ContinuousMap.inclusion hU
  let g : C(enlargedBlock k, initialBlocks (n + 1)) := ContinuousMap.inclusion hV
  let second (p : (Fin n → H₂ ProjectiveLine) × H₂ ProjectiveLine) :=
    (stageSum (n := n) (by omega) p.1, Hmap (inside k) p.2)
  let final (p : H₂ (initialBlocks n) × H₂ (enlargedBlock k)) := Hmap f p.1 + Hmap g p.2
  let : ContractibleSpace ↥(initialBlocks n ⊓ enlargedBlock k) := contractible_prefix_overlap k hn
  have hfinal : Function.Bijective final :=
    inclusion_pair_sum_bijective (initialBlocks n) (enlargedBlock k) (initialBlocks (n + 1))
      (prefix_step k) hU hV
  have he : stageSum h = final ∘ second ∘
      (fun c => ((fun i : Fin n => c i.castSucc), c (Fin.last n))) := by
    funext c
    change (∑ i, Hmap (coreInPrefix h i) (c i)) =
      Hmap f (∑ i : Fin n, Hmap (coreInPrefix (n := n) (by omega) i) (c i.castSucc)) +
        Hmap g (Hmap (inside k) (c (Fin.last n)))
    rw [Fin.sum_univ_castSucc, map_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      exact (LinearMap.congr_fun (integralSingularHomologyMap_comp 2
        (coreInPrefix (n := n) (by omega) i) f) (c i.castSucc))
    · exact LinearMap.congr_fun (integralSingularHomologyMap_comp 2 (inside k) g) _
  rw [he]
  exact hfinal.comp ((ih.prodMap (inside_bijective k)).comp (snoc_bijective n))

private theorem stage_bijective (n : ℕ) (h : n + 1 ≤ 8) : Function.Bijective (stageSum h) := by
  induction n with
  | zero => exact stage_one
  | succ n ih => exact stage_succ _ (by omega) h (ih (by omega))

/-- Every integral 2-class has unique coefficients in the original eight core inclusions,
as a sum of images of integral 2-classes of their original projective lines. -/
theorem core_homology_sum_bijective : Function.Bijective
    (fun c : Fin 8 → H₂ ProjectiveLine => ∑ i, Hmap (core i) (c i)) := by
  let e : ↥(initialBlocks 8) ≃ₜ Plumbing :=
    (Homeomorph.setCongr
      (congrArg (fun U : Opens Plumbing => (U : Set Plumbing)) prefix_final)).trans
      (Homeomorph.Set.univ Plumbing)
  let F := integralSingularHomologyHomotopyEquiv 2 e.toHomotopyEquiv
  have h : (fun c : Fin 8 → H₂ ProjectiveLine => ∑ i, Hmap (core i) (c i)) =
      F ∘ stageSum (n := 8) le_rfl := by
    funext c
    change _ = Hmap (ContinuousMap.ofClass e) (∑ i, Hmap (coreInPrefix le_rfl i) (c i))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact LinearMap.congr_fun (integralSingularHomologyMap_comp 2 (coreInPrefix le_rfl i)
      (ContinuousMap.ofClass e)) _
  rw [h]
  exact F.bijective.comp (stage_bijective 7 (by decide))

end Smoothability.EightPlumbing
