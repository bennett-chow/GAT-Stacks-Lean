/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatGlobalLimit
import RicciFlow.VolumeDichotomy.ClosedForwardHeatInitialLimit

/-! # Extending a bounded forward limit to its prescribed initial slice -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Interior smoothness through a later terminal time and the actual uniform
initial modulus give the weak-endpoint forward-solver contract. -/
theorem closedForward_extend_initial_slice
    {a h b D : ℝ} (_hah : a < h) (hhb : h < b)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (v : ℝ × M → ℝ) (φ : M → ℝ)
    (hφ : Continuous φ) (hφRange : ∀ x, φ x ∈ Icc 0 1)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo a b ×ˢ univ))
    (hvEq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v (s, x))
      (laplacian (LeviCivita (G t)) (G t) (fun y => v (t, y)) x) t)
    (hvRange : ∀ t ∈ Ioo a b, ∀ x, v (t, x) ∈ Icc 0 1)
    (hmod : ∀ t ∈ Ioo a b, ∀ x, |v (t, x) - φ x| ≤ D * (t - a)) :
    ∃ U : ℝ → M → ℝ,
      ContinuousOn (uncurry U) (Icc a h ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry U) (Ioo a h ×ˢ univ) ∧
      U a = φ ∧ (∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc 0 1) ∧
      ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
        (laplacian (LeviCivita (G t)) (G t) (U t) x) t := by
  classical
  let U : ℝ → M → ℝ := fun t x => if t = a then φ x else v (t, x)
  have hinit : U a = φ := by funext x; simp only [U,ite_eq_left rfl]
  have hUint : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry U)
      (Ioo a b ×ˢ univ) := hv.congr (fun z hz => by
        change (if z.1 = a then φ z.2 else v (z.1,z.2)) = v z
        rw [ite_eq_right (ne_of_gt hz.1.1)]
        )
  have hclosedMod : ∀ t ∈ Icc a h, ∀ x, |U t x-φ x| ≤ D*(t-a) := by
    intro t ht x
    by_cases he : t = a
    · subst t
      simp only [U,ite_eq_left rfl,sub_self,abs_zero,mul_zero,le_refl]
    · simpa only [U,ite_eq_right he] using
        hmod t ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2.trans_lt hhb⟩ x
  refine ⟨U,?_,hUint.mono (prod_mono (Ioo_subset_Ioo le_rfl hhb.le) Subset.rfl),
    hinit,?_,?_⟩
  · intro z hz
    by_cases he : z.1 = a
    · rcases z with ⟨t,x⟩
      change t = a at he
      subst t
      exact closedForward_continuousWithinAt_initial hφ hinit hclosedMod x
    · have ht : z.1 ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hz.1.1 (Ne.symm he),hz.1.2.trans_lt hhb⟩
      exact (hUint.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨ht,mem_univ z.2⟩)).continuousAt.continuousWithinAt
  · intro t ht x
    by_cases he : t = a
    · simpa only [U,ite_eq_left he] using hφRange x
    · simpa only [U,ite_eq_right he] using
        hvRange t ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2.trans_lt hhb⟩ x
  · intro t ht x
    have ht' : t ∈ Ioo a b := ⟨ht.1,ht.2.trans hhb⟩
    have hsli : U t = fun y => v (t, y) := by
      funext y
      simp only [U,ite_eq_right (ne_of_gt ht.1)]
    rw [hsli]
    apply (hvEq t ht' x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
    simp only [U,ite_eq_right (ne_of_gt hs.1)]

end RicciFlow.VolumeDichotomy
