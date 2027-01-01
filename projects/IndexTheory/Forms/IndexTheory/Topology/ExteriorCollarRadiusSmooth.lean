import IndexTheory.Topology.ExteriorCollarRadius
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic.NormNum

/-! # The actual collar radius is a smooth submersion on the open end -/
noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {n : ℕ} {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  {K : Set M}

theorem exteriorCollarRadius_eventuallyEq_endCoordinate
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    (z : L) {r : ℝ} (hr : 0 < r) :
    exteriorCollarRadius e =ᶠ[𝓝 (p (z, r))] fun x => (p.symm x).2 := by
  have hs : (z, r) ∈ p.source := hsource ⟨mem_univ z, hr⟩
  have ht := p.map_source hs
  have hc : ContinuousAt (fun x => (p.symm x).2) (p (z, r)) :=
    (p.contMDiffOn_invFun.contMDiffAt (p.open_target.mem_nhds ht)).continuousAt.snd
  have hpos : ∀ᶠ y in 𝓝 (p (z, r)), 0 < (p.symm y).2 :=
    hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show (p.symm (p (z, r))).2 ∈ Ioi (0 : ℝ) by
      have heq := congrArg Prod.snd (p.left_inv hs)
      exact heq.symm ▸ hr))
  filter_upwards [p.open_target.mem_nhds ht, hpos] with y hy hyr
  have heq : y = (e ((p.symm y).1, ⟨(p.symm y).2, by exact hyr.le⟩) : M) := by
    rw [← hp (p.symm y).1 (p.symm y).2 hyr]
    exact (p.right_inv hy).symm
  calc
    exteriorCollarRadius e y = exteriorCollarRadius e
        (e ((p.symm y).1, ⟨(p.symm y).2, by exact hyr.le⟩)) := congrArg (exteriorCollarRadius e) heq
    _ = (p.symm y).2 := exteriorCollarRadius_apply e hzero _

/-- The derivative of the actual radius is the last coordinate of the inverse
end chart, rather than an independently supplied defining function. -/
theorem mfderiv_exteriorCollarRadius
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    (z : L) {r : ℝ} (hr : 0 < r) :
    MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) ∧
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) =
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
          (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) p.symm (p (z, r))) ∧
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) ≠ 0 := by
  have hs : (z, r) ∈ p.source := hsource ⟨mem_univ z, hr⟩
  have ht := p.map_source hs
  have hi := p.symm.mdifferentiableAt (by simp) ht
  have hc : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ)
      (fun x => (p.symm x).2) (p (z, r)) := mdifferentiableAt_snd.comp _ hi
  have he := exteriorCollarRadius_eventuallyEq_endCoordinate e hzero p hsource hp z hr
  have hd : mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) =
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) p.symm (p (z, r))) := by
    rw [he.mfderiv_eq]
    change mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (Prod.snd ∘ p.symm) (p (z, r)) = _
    rw [mfderiv_comp _ mdifferentiableAt_snd hi, mfderiv_snd]
    rfl
  refine ⟨hc.congr_of_eventuallyEq he, hd, ?_⟩
  let Q := (p.symm.isLocalDiffeomorphAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) ∞ ht).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨v, hv⟩ := Q.surjective (0, (1 : ℝ))
  intro hz
  have h := congrArg (fun A => A v) hd
  rw [hz] at h
  change 0 = (Q v).2 at h
  rw [hv] at h
  norm_num at h

end IndexTheory
