import Continuation.KirbySiebenmannCosets.Fiber
import Mathlib.Analysis.Normed.Module.Convex

/-! A nonidentity coset in the original planar homeomorphism group, joined to the base vertex. -/
noncomputable section
open Set Metric Topology TauCeti CategoryTheory Convexity
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

private theorem not_isPLOn_real_square : ¬ IsPLOn (fun x : ℝ => x ^ 2) univ := by
  intro h
  obtain ⟨U, hU, hA⟩ := h 0 trivial
  rw [nhdsWithin_univ] at hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let S := ball (0 : ℝ) r
  obtain ⟨n, C, A, hc, hcov, he⟩ := hA.mono hsub
  have hfin (i : Fin n) : (S ∩ C i).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    have hm := ((convex_ball (0 : ℝ) r).inter (hc i).convex).midpoint_mem hx hy
    have hmid := (A i).toAffineMap.map_midpoint x y
    change A i (midpoint ℝ x y) = midpoint ℝ (A i x) (A i y) at hmid
    rw [← he i hm, ← he i hx, ← he i hy] at hmid
    simp only [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv] at hmid
    by_contra hxy
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have hinf : S.Infinite := infinite_of_mem_nhds 0 (Metric.ball_mem_nhds _ hr)
  apply hinf
  apply (Set.finite_iUnion hfin).subset
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

/-- A continuous, zero-preserving quadratic shear on the whole plane over a parameter base. -/
def quadraticShearFamily {P : Type*} [TopologicalSpace P] (a : C(P, ℝ)) :
    TopologicalHomeomorphismFamily P (ℝ × ℝ) := by
  let h : P × (ℝ × ℝ) ≃ₜ P × (ℝ × ℝ) :=
    { toFun := fun z => (z.1, z.2.1, z.2.2 + a z.1 * z.2.1 ^ 2)
      invFun := fun z => (z.1, z.2.1, z.2.2 - a z.1 * z.2.1 ^ 2)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨h, fun _ => rfl, fun p => by change (p, 0, 0 + a p * 0 ^ 2) = _; simp⟩

private theorem squareShear_not_mem (n : SimplexCategory)
    (a : C(SimplexCategory.toTop₀.obj n, ℝ)) (p : SimplexCategory.toTop₀.obj n) (ha : a p = 1) :
    quadraticShearFamily a ∉ simplexPLSubgroup (ℝ × ℝ) n := by
  rintro ⟨⟨k, hk, he⟩, _⟩
  let w : Fin (n.len + 1) → ℝ := p.weights
  let L : ℝ →ᴬ[ℝ] (Fin (n.len + 1) → ℝ) × (ℝ × ℝ) :=
    (ContinuousAffineMap.const ℝ ℝ w).prod (ContinuousLinearMap.inl ℝ ℝ ℝ).toContinuousAffineMap
  let j (t : StdSimplex ℝ (Fin (n.len + 1))) : Fin (n.len + 1) → ℝ := t.weights
  have hm : MapsTo L univ (range j ×ˢ univ) :=
    fun _ _ => ⟨⟨p, rfl⟩, trivial⟩
  have h := hk.comp (isPLOn_continuousAffineMap L univ) hm
  have hb := (isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap univ).comp h (mapsTo_univ _ _)
  apply not_isPLOn_real_square
  apply hb.congr
  intro x _
  have he' := congrArg Prod.snd (he p (x, 0))
  change (k (w, x, 0)).2 = 0 + a p * x ^ 2 at he'
  change x ^ 2 = (k (w, x, 0)).2
  simpa only [ha, one_mul, zero_add] using he'.symm

/-- The vertex associated to the actual unit-coefficient quadratic shear differs from
the identity coset. This distinguishes individual simplices, independently of components. -/
theorem quadraticShear_nonidentity_vertex :
    (topPLProjection (ℝ × ℝ)).app _ (quadraticShearFamily
      (ContinuousMap.const (SimplexCategory.toTop₀.obj ⦋0⦌) (1 : ℝ))) ≠
        topPLIdentityVertex (ℝ × ℝ) := by
  intro he
  have h := (topPLProjection_eq_iff (ℝ × ℝ) ⦋0⦌ 1 _).mp he.symm
  apply squareShear_not_mem ⦋0⦌ (ContinuousMap.const (SimplexCategory.toTop₀.obj ⦋0⦌) 1)
    (StdSimplex.single 0) rfl
  simpa only [inv_one, one_mul] using h

end Smoothability.TopologicalHomeomorphismFamily
